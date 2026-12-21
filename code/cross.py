"""Alternative rank and support calculation using C++ and exact large-prime reduction."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from arrays import DATA, SIZES, require


HERE = Path(__file__).resolve().parent


def unpack(n, d, path):
    """Decode without the arrays.expand routine, using column sums."""
    records = (DATA / f'{n}-{d}.txt').read_text('ascii').splitlines()
    require(len(records) == SIZES[n, d], 'count')
    with path.open('w', encoding='ascii') as f:
        print(n, n, len(records)*(d-2), file=f)
        for record in records:
            words = record.split()
            require(len(words) == d-2, 'dimension')
            for w in words:
                seq = list(range(n)) + list(map(int, w))
                require(len(seq) == n*(n-1), 'length')
                require(all(len(set(seq[j::n]))==n-1 for j in range(n)), "ambiguous column")
                seq += [sum(range(n)) - sum(seq[j::n]) for j in range(n)]
                for i in range(0, n*n, n):
                    print(''.join(chr(97+c) for c in seq[i:i+n]), file=f)


def check_results(n,d,output):
    rows = output.splitlines()
    require(len(rows) == SIZES[n,d]+2, "wrong number of output records")
    require(rows[-2]==f"{SIZES[n,d]} distinct alternative invariants","distinctness")
    edge_sets, profiles, table = {}, {}, {}
    total = ordinary = extendible = 0
    for i,row in enumerate(rows[:-2],1):
        tag,*values = row.split()
        record,edges,*data = map(int,values)
        require(tag=="record" and record==i,"wrong record number")
        if edges:
            edge_sets[i] = edges
        if (n,d)==(8,4):
            sizes = dict(zip(data[::2],data[1::2]))
            require(2*len(sizes)==len(data) and all(0<=k<=4 and c>0 for k,c in sizes.items()),
                    "bad matching counts")
            require(bool(sizes)==(i>2127),"wrong partition status")
            if sizes:
                table[i-2127] = tuple(sizes.get(k,0) for k in range(5))
            total += sum(sizes.values())
            if sizes and max(sizes)>0:
                profiles[i-2127] = sizes
            else:
                ordinary += sizes.get(0,0)
                if edges and i>2127:
                    require(sizes=={0:1},"unexpected ordinary matching profile")
        else:
            require(data==[int(i>{(7,4):5,(8,5):38,(9,5):232}[n,d])],"extension status")
            extendible += data[0]
    print(rows[-2])
    if (n,d)==(8,4):
        require(edge_sets == {410:128,452:128,924:64,944:64,2009:64,2135:128,2142:128,
                              2143:448,2145:1120,2163:576},'wrong surviving edges')
        require(profiles == {16:{4:16},18:{0:60,4:764},36:{3:8,4:100}},'wrong matchings')
        per = [tuple(map(int,t.split())) for t in (DATA/'partitions.txt').read_text('ascii').splitlines()]
        require(len(per)==38 and {t[0]:t[1:] for t in per}==table,'per-record partition counts')
        print('C++ confirmed the 38 rows of partitions.txt')
        require(ordinary==69 and total==1017,'partition count')
        print("Surviving edge sets",edge_sets)
        print(total,"partitions,",len(profiles),"switchable species",profiles)
    else:
        require(not edge_sets,"unexpected surviving edges")
        print(extendible,"extendible arrays")
    print(rows[-1])


def damaged_inputs(binary,path,work):
    text = path.read_text('ascii')
    header,body = text.split('\n',1)
    # Duplicate a symbol in the first row, damage the alphabet or truncate.
    bad = Path(work)/'damaged.txt'
    for s in [body[1]+body[1:], 'z'+body[1:], body[:-16]]:
        bad.write_text(header+'\n'+s,'ascii')
        r = subprocess.run([str(binary),'4',bad.name], text=True, cwd=work, capture_output=True)
        require(r.returncode==2 and "invalid input or rank invariant" in r.stderr,
                "C++ failed to reject corruption cleanly")
    r = subprocess.run([str(binary),'4',path.name,path.name], text=True, cwd=work, capture_output=True)
    require(r.returncode==2,'multi-file call accepted')
    print("C++ rejected 3 damaged files and a multi-file call")


def main():
    with TemporaryDirectory() as work:
        binary = Path(work) / 'rank_all'
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-pedantic',
                        str(HERE / 'rank_all.cpp'), '-o', str(binary)], check=True)
        for n, d in SIZES:
            name = f'{n}-{d}.txt'
            unpack(n, d, Path(work) / name)
            r = subprocess.run([str(binary), str(d), name], text=True, cwd=work,
                               check=True, stdout=subprocess.PIPE)
            check_results(n,d,r.stdout)
            if (n,d)==(7,4):
                damaged_inputs(binary,Path(work)/name,work)
            s = r.stdout.strip().splitlines()[-1]
            require(s.startswith(f'{name} inputs {SIZES[n,d]} nullities '), s)
            if (n, d) == (8, 4):
                require(s.endswith('0=1844243 1=91001 2=4492 3=99 4=5 edges '
                                   '0=2155 64=3 128=4 448=1 576=1 1120=1 triangles 0'), s)
            else:
                require(s.endswith(f'edges 0={SIZES[n,d]} triangles 0'), s)
    print('PASS   alternative invariants, rank, support and partition calculations')
