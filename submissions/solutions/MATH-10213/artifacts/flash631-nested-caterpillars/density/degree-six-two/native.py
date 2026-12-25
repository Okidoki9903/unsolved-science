"""Feed the checked half-profile residual to the existing native matcher."""
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter
import os
import subprocess

HERE=Path(__file__).resolve().parent
L=run_path(str(HERE/"halves.py"))
P=run_path(str(HERE/"pairings.py"))
ADDITION=r"""
    static long[] auditedRows;

    static void AuditAssignment()
    {
        int count=0;
        for(int mark=0;mark<=top;++mark) {
            if(assignedAt[mark]!=stamp) continue;
            int row=assignedTo[mark];
            if(row<0 || row>=n || auditedRows[row]==stamp || fixedAt[mark]==stamp
                || (low[row]!=mark && high[row]!=mark)) throw new Exception("invalid witness assignment");
            auditedRows[row]=stamp;
            ++count;
        }
        if(count!=n) throw new Exception("missing private assignment");
    }

    static void ReadResidual(string path)
    {
        long[] hits=new long[tables.Length];
        auditedRows=new long[n];
        using(var input = new StreamReader(path)) {
            int groupCount=int.Parse(input.ReadLine());
            string[][] groups=new string[groupCount][];
            for(int c=0;c<groupCount;++c) {
                groups[c]=new string[int.Parse(input.ReadLine())];
                for(int i=0;i<groups[c].Length;++i) {
                    string h=input.ReadLine();
                    if (h.Length!=length/2 || h[h.Length-1]!='L'
                        || h.Any(x=>x!='L' && x!='R') || h.Contains("LLL") || h.Contains("RRR"))
                        throw new Exception("invalid half word");
                    groups[c][i]=h;
                }
            }
            int pairCount=int.Parse(input.ReadLine());
            var seen=new HashSet<int>();
            for (int p=0;p<pairCount;++p) {
                int[] pair=input.ReadLine().Split(' ').Select(int.Parse).ToArray();
                int a=pair[0],b=pair[1];
                if (a>b || !seen.Add(a*groupCount+b)) throw new Exception("invalid group pair");
                for(int i=0;i<groups[a].Length;++i)
                    for(int j=a==b?i:0;j<groups[b].Length;++j) {
                        for(int t=0;t<length/2;++t) {
                            moves[t]=groups[a][i][t]=='L';
                            moves[length-1-t]=groups[b][j][t]=='L';
                        }
                        moves[length/2]=false;
                        ++words;
                        bool covered=false;
                        for(int k=0;k<tables.Length;++k)
                            if(Match(tables[k],false) || Match(tables[k],true)) {
                                AuditAssignment();
                                hits[k]++;
                                covered=true;
                                break;
                            }
                        if(!covered) {
                            ++missing;
                            if(missing<=12) Console.WriteLine(new string(moves.Select(v=>v?'L':'R').ToArray()));
                        }
                    }
            }
        }
        Console.WriteLine("hits="+String.Join(",",hits.Select(v=>v.ToString()).ToArray()));
    }
"""


def residual(m,path):
    profiles=L["H"]["bank"](m)
    half=L["exact_halves"](m,profiles)
    pairs=[(i,j) for i,a in enumerate(half) for j,b in enumerate(half)
           if i<=j and L["eligible"](a,b)]
    with path.open("w",encoding="ascii",newline="\n") as f:
        f.write(f"{len(half)}\n")
        for group in half.values():
            f.write(str(len(group))+"\n")
            f.write("\n".join(group)+"\n")
        f.write(str(len(pairs))+"\n")
        for i,j in pairs:
            f.write(f"{i} {j}\n")
    return len(half),sum(map(len,half.values())),len(pairs)


def table_bank(m):
    raw=P["raw"]
    priority=[]
    for name,turn in (("cycle-",False),("cycle+",True),("cycle-",True),("cycle+",False),
                      ("O",False),("H",False),("H0",False),("O",True),("H",True),("H0",True)):
        table,unit=raw(m,name)
        if turn:
            W,g=table[unit]
            table[unit]=W-1,-g
        priority.append(" ".join(str(i) for row in table for i in row))
    return list(dict.fromkeys(priority+list(P["stream"](m))))


def compile_program(folder,source):
    path=folder/"Labels.cs"
    path.write_text(source,encoding="utf-8")
    exe=folder/"Labels.exe"
    if os.name=="nt":
        compiler=Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
        command=[str(exe)]
        compilation=[str(compiler),"/nologo","/optimize+","/out:"+str(exe)]
    else:
        command=["mono",str(exe)]
        compilation=["mcs","-optimize+","-out:"+str(exe)]
    subprocess.run([*compilation,str(path)],check=True)
    return command


def upstream_source():
    return (HERE.parent/"degree-six"/"Small.cs").read_text(encoding="utf-8")


def small_check(orders):
    output=[]
    with TemporaryDirectory() as temp:
        folder=Path(temp)
        command=compile_program(folder,upstream_source())
        table=folder/"tables.txt"
        for n in orders:
            if n not in range(2,43,4):
                raise ValueError("small census order must be 2,6,...,42")
            now=perf_counter()
            table.write_text("\n".join(P["stream"](n//4))+"\n",encoding="ascii")
            text=subprocess.check_output([*command,str(table)],text=True,timeout=1800).strip()
            count=(P["fib"](n)+P["fib"](n//2))//2
            if text!=f"n={n} shapes={count} unmatched=0":
                raise ValueError(("small native census did not close",n,text))
            output.append({"n":n,"shapes":count,"unmatched":0,
                           "wall_seconds":round(perf_counter()-now,3)})
            print(text,flush=True)
    return output


def residual_check(m):
    start=perf_counter()
    with TemporaryDirectory() as temp:
        folder=Path(temp)
        profile=folder/"residual.txt"
        groups,half_count,pairs=residual(m,profile)
        table=folder/"tables.txt"
        table.write_text("\n".join(table_bank(m))+"\n",encoding="ascii")
        text=upstream_source()
        if text.count("        Words(1);")!=1 or text.count("    static void Main")!=1:
            raise ValueError("native matcher source interface changed")
        text=text.replace("        Words(1);","        ReadResidual(args[1]);")
        text=text.replace("    static void Main",ADDITION+"\n    static void Main")
        command=compile_program(folder,text)
        run=perf_counter()
        output=subprocess.check_output([*command,str(table),str(profile)],text=True,timeout=360).splitlines()
        native_seconds=perf_counter()-run
    n=4*m+2
    target=L["H"]["summarize"](m)["shapes"]
    match=f"n={n} shapes={target} unmatched="
    if output[-1]!=match+"0":
        raise ValueError(("native census count disagrees",m,output[-1],target))
    return {"m":m,"shapes":target,"unmatched":int(output[-1][len(match):]),
            "groups":groups,"half_words":half_count,"group_pairs":pairs,
            "tables_used":{str(i):int(x) for i,x in enumerate(output[-2][5:].split(",")) if x!="0"},
            "first_gaps":output[:-2],"native_seconds":round(native_seconds,3),"wall_seconds":round(perf_counter()-start,3)}
