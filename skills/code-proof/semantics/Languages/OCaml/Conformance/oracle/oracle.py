# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Native oracle: compiler-derived signature, typed renderers, isolated cases."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'Frontend'))
import ocamltool

MIN, MAX=-(2**62),2**62-1
# OCaml.callDepthLimit (Semantics/Interp.lean): a call made while CALL_DEPTH user
# function calls are active ends the case with RESOURCE, on both sides. exit is
# not an exception, so no handler of the program can intercept it.
CALL_DEPTH=256
DEPTH_TEMPLATE="""exception Opaque of string
let depth = ref 0
let call f =
  if !depth >= {} then (print_endline "RESOURCE"; exit 0);
  incr depth;
  match f () with
  | v -> decr depth; v
  | exception e -> decr depth; raise e
"""
DEPTH=DEPTH_TEMPLATE.format(CALL_DEPTH)
import re as _re
def depth_of(path):
    """The program's bound: its `(* lhl-depth: N` + `*)` marker (Program.depthLimit),
    else CALL_DEPTH (callDepthLimit)."""
    m=_re.findall(r'^\(\* lhl-depth: ([0-9]+)\n\*\)$',Path(path).read_text(),_re.M)
    return int(m[0]) if m else CALL_DEPTH

def literal(v,t):
    # Strings slice: a string {"str": s} (one char per byte, code points < 256), a char {"char": n}.
    if t==['string'] and isinstance(v,dict) and set(v)=={'str'} and isinstance(v['str'],str) and all(ord(c)<256 for c in v['str']):
        return '"'+''.join('\\x%02x'%ord(c) for c in v['str'])+'"'
    if t==['char'] and isinstance(v,dict) and set(v)=={'char'} and isinstance(v['char'],int) and not isinstance(v['char'],bool) and 0<=v['char']<256:
        return "'\\x%02x'"%v['char']
    if t and t[0]=='enum' and isinstance(v,dict) and set(v)=={'ctor'} and v['ctor'] in t[2:]:
        mod=''.join(m+'.' for m in t[1].split('.')[:-1])
        return 'Prog.'+mod+v['ctor']
    if t==['int'] and isinstance(v,int) and not isinstance(v,bool) and MIN<=v<=MAX: return '('+str(v)+')'
    if t==['bool'] and isinstance(v,bool): return 'true' if v else 'false'
    if t==['unit'] and v=={'unit':True}: return '()'
    if t==['string'] and isinstance(v,dict) and set(v)=={'string'} and all(32<=ord(c)<=126 and c not in '\\"' for c in v['string']): return '"'+v['string']+'"'
    if t[0]=='list' and isinstance(v,list): return '['+';'.join(literal(x,t[1]) for x in v)+']'
    if t[0]=='option':
        if v is None: return 'None'
        if isinstance(v,dict) and set(v)=={'some'}: return '(Some '+literal(v['some'],t[1])+')'
    if t[0]=='tuple' and isinstance(v,dict) and set(v)=={'tuple'} and len(v['tuple'])==len(t)-1:
        return '('+','.join(literal(x,ty) for x,ty in zip(v['tuple'],t[1:]))+')'
    raise ValueError('case argument/type outside slice: '+repr((v,t)))

def printer(t,strings=False):
    if t==['int']: return 'string_of_int'
    # Strings slice: any bytes, escaped as String.escaped (Harness.OCaml.escaped); a char as its code.
    if strings and t==['string']: return '(fun s -> "s" ^ string_of_int (String.length s) ^ ":" ^ String.escaped s)'
    if strings and t==['char']: return '(fun c -> string_of_int (Char.code c))'
    if t==['bool']: return 'string_of_bool'
    if t==['unit']: return '(fun () -> "()")'
    if t==['string']: return '(fun s -> "s" ^ string_of_int (String.length s) ^ ":" ^ s)'
    # Extended slice: enums print their constructor name (generated match, compiler-typed).
    if t and t[0]=='enum':
        mod=''.join(m+'.' for m in t[1].split('.')[:-1])
        return '(function '+' | '.join(f'Prog.{mod}{c} -> "{c}"' for c in t[2:])+')'
    # Extended slice: an immutable record prints as the tuple of its fields in
    # declaration order (the translation's representation).
    if t and t[0]=='record':
        mod=''.join(m+'.' for m in t[1].split('.')[:-1])
        ns=['x'+str(i) for i in range(len(t)-2)]
        pat='{'+'; '.join(('Prog.'+mod if i==0 else '')+f[0]+' = '+n for i,(f,n) in enumerate(zip(t[2:],ns)))+'}'
        return '(fun '+pat+' -> "(" ^ '+' ^ "," ^ '.join('('+printer(f[1],strings)+') '+n for f,n in zip(t[2:],ns))+' ^ ")")'
    if t[0]=='list': return '(fun xs -> "[" ^ String.concat "," (List.map '+printer(t[1],strings)+' xs) ^ "]")'
    if t[0]=='option': return '(function None -> "None" | Some x -> "Some(" ^ ('+printer(t[1],strings)+') x ^ ")")'
    if t[0]=='tuple':
        ns=['x'+str(i) for i in range(len(t)-1)]
        return '(fun ('+','.join(ns)+') -> "(" ^ '+ ' ^ "," ^ '.join('('+printer(ty,strings)+') '+n for ty,n in zip(t[1:],ns))+' ^ ")")'
    raise ValueError('oracle printer type outside slice: '+repr(t))

LIB=re.compile(r'^\(\* lhl-lib:([A-Za-z0-9_,]*)\n\*\)$',re.M)
def ocaml_type(t):
    if t in (['int'],['bool'],['unit'],['string']): return t[0]
    if t[0] in ('list','option'): return ocaml_type(t[1])+' '+t[0]
    if t[0]=='tuple': return '('+' * '.join(ocaml_type(x) for x in t[1:])+')'
    raise ValueError('oracle type outside slice: '+repr(t))
def build(path,cases,d):
    hidden_msgs='(* lhl-extended\n*)' in Path(path).read_text()
    strings='(* lhl-strings\n*)' in Path(path).read_text()
    src=Path(d)/'prog.ml'; src.write_bytes(Path(path).read_bytes())
    lib=LIB.findall(Path(path).read_text())
    r=ocamltool.compiler([*ocamltool.PIN['flags'],'-bin-annot',*(['-bin-annot-occurrences'] if lib else []),'-c','prog.ml'],d)
    if r.returncode: raise RuntimeError('oracle program compile failed: '+r.stderr)
    if lib:
        # library-mode signatures (the Immediate64 type rule, labels)
        stdlib=str(ocamltool.ROOT/'lib/ocaml')
        tree=json.loads(ocamltool.run_helper('--lib','Prog',f'{d}={d}',f'{stdlib}={stdlib}'))
    else:
        tree=json.loads(ocamltool.dump(Path(d)/'prog.cmt',src))
    sigs={}; exns={}
    for item in tree['items']:
        if item['k']=='Tstr_value':
            for v in item['bindings']:
                name=v['pat']['id'].rsplit('_',1)[0]; sigs[name]=v['expr']['type']
        if item['k']=='Tstr_exception': exns[item['name']]=item['args']
    clauses=[]
    for name,ts in exns.items():
        ns=['x'+str(i) for i in range(len(ts))]
        pat='Prog.'+name
        if ns: pat+=' '+(ns[0] if len(ns)==1 else '('+','.join(ns)+')')
        rendered=json.dumps('EXC '+name)
        if ns: rendered+=' ^ "(" ^ '+' ^ "," ^ '.join('('+printer(t,strings)+') '+n for t,n in zip(ts,ns))+' ^ ")"'
        clauses.append('| '+pat+' -> '+rendered)
    # Library mode: an opaque raise's exception (dump.ml instrument).
    clauses += ['| Lhl_depth.Opaque n -> "EXC " ^ n']
    # Extended programs: the message of Invalid_argument/Failure is not compared (the
    # printf raises produce an hidden message in the translation); Assert_failure
    # prints its location payload.
    if hidden_msgs:
        clauses += ['| Invalid_argument _ -> "EXC Invalid_argument(<hidden>)"',
                    # --intconv: Scanf's failure (Base's Hex.of_string lets it escape).
                    '| Scanf.Scan_failure _ -> "EXC Scan_failure(<hidden>)"',
                    '| Failure _ -> "EXC Failure(<hidden>)"',
                    '| Assert_failure (f,l,c) -> "EXC Assert_failure(s" ^ string_of_int (String.length f) ^ ":" ^ f ^ "," ^ string_of_int l ^ "," ^ string_of_int c ^ ")"']
    else: clauses += ['| Invalid_argument s -> "EXC Invalid_argument(" ^ ('+printer(['string'],strings)+') s ^ ")"',
                '| Failure s -> "EXC Failure(" ^ ('+printer(['string'],strings)+') s ^ ")"']
    clauses += ['| Not_found -> "EXC Not_found"','| Division_by_zero -> "EXC Division_by_zero"',
                '| Exit -> "EXC Exit"','| Stack_overflow -> "EXC Stack_overflow"',
                '| Out_of_memory -> "EXC Out_of_memory"',
                '| e -> "EXC UNMODELLED " ^ Printexc.to_string e']
    code='let show_exc = function\n'+'\n'.join(clauses)+'\nlet run f = try "OK " ^ f () with e -> show_exc e\nlet () = print_endline (match int_of_string Sys.argv.(1) with\n'
    for i,(name,args) in enumerate(cases):
        t=sigs[name]; ats=[]; lbs=[]
        # labelled parameters are passed by label (dump.ml ty: [arrow, a, b, ~l or ?l])
        while t[0]=='arrow': ats.append(t[1]); lbs.append(t[3] if len(t)>3 else ''); t=t[2]
        if len(args)!=len(ats): raise ValueError('oracle case arity')
        if lib and any(l.startswith('?') for l in lbs): raise ValueError('oracle optional parameter')
        # Library mode: an argument or result of an Immediate64 type (int after
        # the rule, abstract to the harness) crosses by Obj.repr/Obj.obj, an
        # identity on immediates; a wrong rule shows as a disagreement.
        arg=(lambda v,ty: '(Obj.obj (Obj.repr '+literal(v,ty)+'))') if lib else literal
        call='Prog.'+name+' '+' '.join((l+':' if l else '')+arg(v,ty) for v,ty,l in zip(args,ats,lbs))
        res=f'(Obj.obj (Obj.repr ({call})) : {ocaml_type(t)})' if lib else f'({call})'
        code+=f'| {i} -> run (fun () -> ({printer(t,strings)}) {res})\n'
    code+='| _ -> failwith "harness index")\n'
    (Path(d)/'main.ml').write_text(code)
    # The executable runs the depth-counted copy (DEPTH, dump.ml instrument): same
    # program, same strict flags, plus the counter OCaml.callFunc keeps.
    inst=Path(d)/'inst'; inst.mkdir()
    (inst/'lhl_depth.ml').write_text(DEPTH_TEMPLATE.format(depth_of(path)))
    ocamltool.instrument(src,inst/'prog.ml',[o for o in (lib[0].split(',') if lib else []) if o],lib=bool(lib))
    for unit in ('lhl_depth.ml','prog.ml'):
        r=ocamltool.compiler([*ocamltool.PIN['flags'],'-c',unit],inst)
        if r.returncode: raise RuntimeError('oracle instrumented compile failed: '+r.stderr)
    (inst/'main.ml').write_text(code)
    r=ocamltool.compiler([*ocamltool.PIN['flags'],'lhl_depth.cmx','prog.cmx','main.ml','-o','../run'],inst)
    if r.returncode: raise RuntimeError('oracle harness compile failed: '+r.stderr)
    return str(Path(d)/'run')

def run_oracle(path,cases):
    ocamltool.version()
    with tempfile.TemporaryDirectory() as d:
        exe=build(path,cases,d); out=[]
        for i in range(len(cases)):
            try:
                r=subprocess.run([exe,str(i)],cwd=d,env=ocamltool.env(),capture_output=True,text=True,timeout=10)
            except subprocess.TimeoutExpired:
                out.append('TIMEOUT'); continue
            if r.returncode or len(r.stdout.splitlines())!=1:
                raise RuntimeError('oracle harness failed: '+r.stderr)
            out.append(r.stdout.strip())
        return out
if __name__=='__main__':
    for line in run_oracle(sys.argv[1],json.loads(Path(sys.argv[2]).read_text())): print(line)
