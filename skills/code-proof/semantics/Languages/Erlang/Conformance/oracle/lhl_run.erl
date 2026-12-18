-module(lhl_run).
-export([run/1]).

run([ModText,FuncText,File]) ->
    io:setopts([{encoding,unicode}]),
    {ok,B} = file:read_file(File),
    Args = [decode(A) || A <- json:decode(B)],
    Mod = list_to_atom(ModText),
    Func = list_to_atom(FuncText),
    Parent = self(),
    {Pid,Ref} = spawn_opt(fun() ->
        Out = try apply(Mod,Func,Args) of
            V -> ["OK ",render(V)]
        catch C:R -> ["EXC ",atom_to_list(C),":",render(R)] end,
        Parent ! {self(),Out}
    end,[monitor,{max_heap_size,#{size => 134217728,kill => true,error_logger => false}}]),
    receive
        {Pid,Out} -> io:put_chars(Out), io:nl(), halt(0);
        {'DOWN',Ref,process,Pid,R} ->
            io:format(standard_error,"ERROR case process died: ~w~n",[R]), halt(1)
    after 20000 -> exit(Pid,kill), io:put_chars("TIMEOUT\n"), halt(0)
    end.

decode(V) when is_integer(V) -> V;
decode(V) when is_list(V) -> [decode(X)||X<-V];
decode(#{<<"t">> := Vs}) -> list_to_tuple([decode(X)||X<-Vs]);
decode(#{<<"a">> := A}) -> binary_to_atom(A,utf8).

render(V) when is_integer(V) -> integer_to_list(V);
render(V) when is_float(V) -> <<B:64>> = <<V/float>>, ["f:",integer_to_list(B)];
render(V) when is_atom(V) -> ["a:",atom_to_list(V)];
render(V) when is_tuple(V) -> ["(",join([render(X)||X<-tuple_to_list(V)]),")"];
render([]) -> "[]";
render([H|T]) -> ["[",render(H),tail(T),"]"];
render(V) when is_function(V) ->
    {name,N} = erlang:fun_info(V,name), {arity,A} = erlang:fun_info(V,arity),
    ["fun:",atom_to_list(N),"/",integer_to_list(A)];
render(V) when is_map(V) ->
    ["#{",join([[render(K),"=>",render(X)] || {K,X} <- lists:sort(maps:to_list(V))]),"}"];
render(_) -> "UNRENDERABLE".
tail([]) -> [];
tail([H|T]) -> [",",render(H),tail(T)];
tail(T) -> ["|",render(T)].
join([]) -> [];
join([X]) -> X;
join([X|Xs]) -> [X,",",join(Xs)].
