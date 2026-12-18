#!/usr/bin/env escript
%%! +S 1:1 +SDcpu 1:1 +SDio 1
-mode(compile).
main(Args) ->
    io:setopts([{encoding,unicode}]),
    Out = try dispatch(Args) catch throw:{reject,R} -> #{<<"reject">> => unicode:characters_to_binary(R)} end,
    io:put_chars(json:encode(Out)), io:nl().
reject(R) -> throw({reject,R}).
dispatch(["kinds"]) -> kinds();
dispatch(["compile",File]) -> frontend(File, none, whole);
dispatch(["compile",File,Dir]) -> frontend(File, Dir, whole);
dispatch(["compile-slice",File]) -> frontend(File, none, slice);
dispatch(["compile-slice",File,Dir]) -> frontend(File, Dir, slice).
%% Mode whole: every raw check rejects at once (the first violation, in source order).
%% Mode slice: attribute and macro-definition checks still reject at once, before
%% compiling; the token checks of each function form are recorded per function and
%% enforced by erl2lhl.py on the functions it translates (the reach set of --slice).
frontend(File, Dir, Mode) ->
    {ok,B} = file:read_file(File),
    case byte_size(B) > 200000 of true -> reject("source size"); false -> ok end,
    %% UTF-8 source (the compiler's default encoding). Non-ASCII characters may occur
    %% only where no token reaches the compiler's code: comments and the skipped payloads
    %% of ignored attributes (doc strings). raw_tokens rejects any other non-ASCII token.
    Chars = case unicode:characters_to_list(B, utf8) of
        L when is_list(L) -> L;
        _ -> reject("source is not UTF-8")
    end,
    Ts = case erl_scan:string(Chars,{1,1},[text]) of
        {ok,T,_} -> T;
        {error,E,_} -> reject(io_lib:format("erl_scan error: ~p",[E]))
    end,
    FnReasons = raw_forms(forms(Ts), Mode, #{}, #{}),
    case compile:file(File,[binary,debug_info,warnings_as_errors,return_errors,return_warnings]) of
        {ok,Mod,Beam,[]} ->
            case atom_to_list(Mod) of "lhl_" ++ _ -> reject("reserved name"); _ -> ok end,
            otp_name(Mod, B, Mode, Dir),
            {ok,{Mod,[{abstract_code,{raw_abstract_v1,Forms}}]}} = beam_lib:chunks(Beam,[abstract_code]),
            case depth(Forms) > 180 of true -> reject("AST depth"); false -> ok end,
            case Dir of none -> ok; _ -> ok = file:write_file(filename:join(Dir,atom_to_list(Mod)++".beam"),Beam) end,
            Raw = maps:from_list([{iolist_to_binary(io_lib:format("~s/~b",[N,A])), unicode:characters_to_binary(R)}
                                  || {function,Pos,N,A,_} <- Forms, {ok,R} <- [maps:find(Pos,FnReasons)]]),
            %% Fail closed: every recorded reason belongs to exactly one function form.
            map_size(Raw) =:= map_size(FnReasons) orelse reject("slice: raw reason without its function"),
            #{<<"module">> => atom_to_binary(Mod), <<"forms">> => enc(Forms), <<"raw">> => Raw};
        {error,Es,Ws} -> reject(io_lib:format("compile error/warning: ~p ~p",[Es,Ws]));
        {ok,_,_,Ws} -> reject(io_lib:format("compile warning: ~p",[Ws]))
    end.
%% An OTP module name is accepted only when translating a slice (no output directory:
%% nothing is loaded) of the verbatim installed OTP source of that module, i.e. the code
%% under verification itself. The oracle (which writes a .beam) still rejects it.
otp_name(Mod, Bytes, Mode, Dir) ->
    case code:which(Mod) of
        non_existing -> ok;
        Beam when Mode =:= slice, Dir =:= none, is_list(Beam) ->
            Src = filename:join([filename:dirname(filename:dirname(Beam)),"src",atom_to_list(Mod)++".erl"]),
            case file:read_file(Src) of
                {ok,Bytes} -> ok;
                _ -> reject("OTP module name")
            end;
        _ -> reject("OTP module name")
    end.

%% Split the token list into forms (each ends with a dot token).
forms([]) -> [];
forms(Ts) ->
    {F,Rest} = lists:splitwith(fun(T) -> erl_scan:category(T) =/= dot end, Ts),
    case Rest of
        [Dot|Rest1] -> [F++[Dot]|forms(Rest1)];
        [] -> [F]
    end.

%% Attributes without run-time semantics: skipped whole, never scanned token by token
%% (their payloads hold doc strings, maps and types); -doc/-moduledoc never reach the
%% abstract code, -spec/-type/-export_type/-deprecated are ignored by erl2lhl.py.
-define(IGNORED, [spec,type,opaque,export_type,deprecated,doc,moduledoc,dialyzer]).
%% Predefined macros a body or a function may use: they expand to an atom or an integer.
-define(PREDEF_OK, ['MODULE','LINE','FUNCTION_NAME','FUNCTION_ARITY']).
-define(PREDEFINED, ['MODULE','MODULE_STRING','FILE','LINE','MACHINE','FUNCTION_NAME',
                     'FUNCTION_ARITY','OTP_RELEASE','FEATURE_AVAILABLE','FEATURE_ENABLED']).

raw_forms([], _Mode, _Defs, Acc) -> Acc;
raw_forms([F|Fs], Mode, Defs, Acc) ->
    case F of
        [T0,A|_] ->
            case erl_scan:category(T0) of
                '-' ->
                    Name = case erl_scan:category(A) of atom -> erl_scan:symbol(A); C -> C end,
                    case Name of
                        module -> raw_tokens(F, Defs), raw_forms(Fs, Mode, Defs, Acc);
                        export -> raw_tokens(F, Defs), raw_forms(Fs, Mode, Defs, Acc);
                        define -> raw_forms(Fs, Mode, define(F, Defs), Acc);
                        compile -> compile_inline(F), raw_forms(Fs, Mode, Defs, Acc);
                        _ ->
                            case lists:member(Name, ?IGNORED) of
                                true -> raw_forms(Fs, Mode, Defs, Acc);
                                false -> reject(io_lib:format("attribute ~p",[Name]))
                            end
                    end;
                _ -> raw_function(F, Fs, Mode, Defs, Acc)
            end;
        _ -> raw_function(F, Fs, Mode, Defs, Acc)
    end.
raw_function(F, Fs, Mode, Defs, Acc) ->
    case Mode of
        whole -> raw_tokens(F, Defs), raw_forms(Fs, Mode, Defs, Acc);
        slice ->
            Acc1 = try raw_tokens(F, Defs), Acc
                   catch throw:{reject,R} -> Acc#{erl_scan:location(hd(F)) => lists:flatten(R)} end,
            raw_forms(Fs, Mode, Defs, Acc1)
    end.

%% -compile({inline, [F/A or {F,A}, ...]}). (inlining preserves the meaning of the code) and
%% -compile({no_auto_import, [F/A, ...]}). (a local definition takes precedence over an
%% auto-imported BIF of that name: erl2lhl.py resolves local functions before BIFs).
compile_inline(F) ->
    Cats = [erl_scan:category(T) || T <- F],
    Ok = case Cats of
        ['-',atom,'(','{',atom,',','['|Rest] ->
            lists:member(lists:nth(5,[erl_scan:symbol(T) || T <- F]), [inline,no_auto_import])
                andalso fa_list(Rest);
        _ -> false
    end,
    Ok orelse reject("attribute compile (only {inline, [F/A, ...]} or {no_auto_import, [F/A, ...]})").
fa_list([atom,'/',integer,']','}',')',dot]) -> true;
fa_list(['{',atom,',',integer,'}',']','}',')',dot]) -> true;
fa_list([atom,'/',integer,','|Rest]) -> fa_list(Rest);
fa_list(['{',atom,',',integer,'}',','|Rest]) -> fa_list(Rest);
fa_list(_) -> false.

%% -define(NAME, Body). or -define(NAME(P1, ..., Pk), Body). with NAME an atom or variable
%% (not predefined; a name and parameter count defined once). epp, inside compile:file,
%% expands every use, and erl2lhl.py translates the expanded abstract code, which it
%% checks node by node. The body's tokens get the same raw checks as function tokens: a
%% body that fails one (a float, a string, a record...) taints the macro, and a function
%% using a tainted macro is rejected with that reason (at once, or per function in slice
%% mode), so taint never reaches a translated function.
define(F, Defs) ->
    Bad = fun(Why) -> reject("attribute define: " ++ Why) end,
    case F of
        [_Minus,_Define,P1,N|Rest0] ->
            (erl_scan:category(P1) =:= '(') orelse Bad("shape"),
            NC = erl_scan:category(N),
            (NC =:= atom orelse NC =:= var) orelse Bad("shape"),
            Name = erl_scan:symbol(N),
            lists:member(Name, ?PREDEFINED) andalso Bad("predefined macro"),
            {Arity, Rest} = case Rest0 of
                [C|R] -> case erl_scan:category(C) of
                    ',' -> {none, R};
                    '(' -> params(R, 0, Bad);
                    _ -> Bad("shape")
                end;
                _ -> Bad("shape")
            end,
            maps:is_key({Name,Arity}, Defs) andalso Bad("redefinition"),
            case lists:reverse(Rest) of
                [Dot,Close|RBody] ->
                    (erl_scan:category(Dot) =:= dot andalso erl_scan:category(Close) =:= ')')
                        orelse Bad("shape"),
                    Body = lists:reverse(RBody),
                    Body =:= [] andalso Bad("empty body"),
                    balanced(Body, 0) orelse Bad("unbalanced parentheses"),
                    Taint = try raw_tokens(Body, Defs), ok
                            catch throw:{reject,R2} -> {taint, lists:flatten(R2)} end,
                    Defs#{{Name,Arity} => Taint};
                _ -> Bad("shape")
            end;
        _ -> Bad("shape")
    end.
balanced([], D) -> D =:= 0;
balanced([T|Ts], D) ->
    case erl_scan:category(T) of
        '(' -> balanced(Ts, D + 1);
        ')' -> D > 0 andalso balanced(Ts, D - 1);
        _ -> balanced(Ts, D)
    end.
%% Macro parameters: distinct variables, then `,` before the body.
params(Ts, K, Bad) ->
    case [erl_scan:category(T) || T <- lists:sublist(Ts, 2)] of
        [')', ','] when K =:= 0 -> {0, tl(tl(Ts))};
        [var, ')'] -> case tl(tl(Ts)) of
            [C|R] -> (erl_scan:category(C) =:= ',') orelse Bad("shape"), {K+1, R};
            _ -> Bad("shape") end;
        [var, ','] -> params(tl(tl(Ts)), K+1, Bad);
        _ -> Bad("macro parameters")
    end.
%% ?NAME or ?NAME(...): a predefined atom/integer macro or a defined macro whose body
%% passed the raw checks (every definition of that name). `??` is rejected.
macro_use([N|Ts], Defs) ->
    case erl_scan:category(N) of
        C when C =:= atom; C =:= var ->
            Name = erl_scan:symbol(N),
            case lists:member(Name, ?PREDEF_OK) of
                true -> Ts;
                false ->
                    case [V || {Nm,_} := V <- Defs, Nm =:= Name] of
                        [] -> reject("macro");
                        Taints ->
                            [reject(R) || {taint,R} <- Taints],
                            Ts
                    end
            end;
        _ -> reject("macro")
    end;
macro_use([], _) -> reject("macro").
%% Decimal, or Base#Digits with Base 2..36; no digit separators; at most 1000 characters.
int_spelling(T) ->
    Txt = erl_scan:text(T),
    Dec = fun(S) -> S =/= [] andalso lists:all(fun(C)-> C >= $0 andalso C =< $9 end, S) end,
    Ok = length(Txt) =< 1000 andalso
        case string:split(Txt, "#") of
            [D] -> Dec(D);
            [Bs, Ds] ->
                Dec(Bs) andalso length(Bs) =< 2 andalso
                    begin Base = list_to_integer(Bs), Base >= 2 andalso Base =< 36 end andalso
                    Ds =/= [] andalso
                    lists:all(fun(C) -> digit(C) < list_to_integer(Bs) end, Ds);
            _ -> false
        end,
    case Ok of true -> ok; false -> reject("integer literal spelling/range") end.
digit(C) when C >= $0, C =< $9 -> C - $0;
digit(C) when C >= $a, C =< $z -> C - $a + 10;
digit(C) when C >= $A, C =< $Z -> C - $A + 10;
digit(_) -> 99.

raw_tokens([], _) -> ok;
raw_tokens([T|Ts], Defs) ->
    case erl_scan:category(T) of
        '?' ->
            case Ts of
                [Q|_] -> erl_scan:category(Q) =:= '?' andalso reject("macro stringify");
                _ -> ok
            end,
            raw_tokens(macro_use(Ts, Defs), Defs);
        %% `#` is a token only in record and map syntax (radix integers such as
        %% 16#FF scan as one integer token): maps (`#{`) pass to the abstract-code
        %% checks of erl2lhl.py; records are rejected before compiling.
        '#' ->
            case Ts of
                [N|_] -> case erl_scan:category(N) of
                    '{' -> raw_tokens(Ts, Defs);
                    _ -> reject("record syntax (#)") end;
                [] -> reject("record syntax (#)")
            end;
        char -> reject("char literal");
        string -> reject("string literal");
        %% Floats: the compiler's value (its exact bit pattern) is translated, whatever
        %% the spelling (2#1.0#e-53 included).
        integer -> int_spelling(T), raw_tokens(Ts, Defs);
        atom ->
            S = atom_to_list(erl_scan:symbol(T)),
            case re:run(S,"^[a-z][A-Za-z0-9_@]*$",[{capture,none}]) of
                match -> ok; nomatch -> reject("atom spelling") end,
            case S of "lhl_" ++ _ -> reject("reserved name"); _ -> ok end,
            raw_tokens(Ts, Defs);
        _ ->
            lists:all(fun(C) -> C < 128 end, erl_scan:text(T)) orelse reject("non-ASCII token"),
            raw_tokens(Ts, Defs)
    end.
depth(T) when is_tuple(T) -> 1 + depth(tuple_to_list(T));
depth(L) when is_list(L) -> 1 + lists:foldl(fun(X,M)-> max(depth(X),M) end,0,L);
depth(_) -> 0.
enc(T) when is_integer(T) -> T;
enc(T) when is_atom(T) -> #{<<"a">> => atom_to_binary(T,utf8)};
enc(T) when is_tuple(T) -> #{<<"t">> => [enc(X)||X<-tuple_to_list(T)]};
enc(T) when is_list(T) -> [enc(X)||X<-T];
enc(T) when is_binary(T) -> #{<<"b">> => binary_to_list(T)};
enc(T) when is_float(T) -> <<B:64>> = <<T/float>>, #{<<"fb">> => B}.

%% Inventory from declarations, never sampled programs. Include auxiliary tags.
kinds() ->
    {ok,{_,[{abstract_code,{raw_abstract_v1,Fs}}]}} = beam_lib:chunks(code:which(erl_parse),[abstract_code]),
    Types = maps:from_list([{N,T} || {attribute,_,type,{N,T,_}} <- Fs]),
    Tags = lists:usort(lists:append([tags(T,Types)||T<-maps:values(Types)])),
    Ops = ["binary:"++atom_to_list(A)||A<-atoms(maps:get(binary_op,Types),Types,[])] ++
          ["unary:"++atom_to_list(A)||A<-atoms(maps:get(unary_op,Types),Types,[])],
    [list_to_binary(S)||S<-lists:usort(Tags++Ops++["attribute:other"])].
atoms({atom,_,A},_,_) -> [A];
atoms({type,_,union,Es},Ts,Seen) -> lists:append([atoms(E,Ts,Seen)||E<-Es]);
atoms({user_type,_,N,_},Ts,Seen) ->
    case lists:member(N,Seen) of true -> []; false -> atoms(maps:get(N,Ts),Ts,[N|Seen]) end;
atoms(_,_,_) -> [].
tags({type,_,tuple,[First|Es]},Ts) ->
    Ns = atoms(First,Ts,[]),
    Base = ["node:"++atom_to_list(N)||N<-Ns],
    Extra = case {Ns,Es} of
        {[attribute],[_,Kind|_]} -> ["attribute:"++atom_to_list(A)||A<-atoms(Kind,Ts,[])];
        {[type],[_,Kind|_]} -> ["type:"++atom_to_list(A)||A<-atoms(Kind,Ts,[])];
        _ -> [] end,
    Base++Extra++tags(Es,Ts);
tags(T,Ts) when is_tuple(T) -> tags(tuple_to_list(T),Ts);
tags(L,Ts) when is_list(L) -> lists:append([tags(E,Ts)||E<-L]);
tags(_,_) -> [].
