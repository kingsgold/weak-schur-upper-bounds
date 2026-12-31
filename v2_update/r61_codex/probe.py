from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import sys
def runone(args):
    line=[62,5,60,16,limit,*args]
    p=run([prog,*map(str,line)],text=True,capture_output=True,timeout=180)
    if p.returncode not in [0,1,3] or p.stderr:
        raise RuntimeError((p.returncode,p.stderr[:120]))
    print(p.stdout.strip(), flush=True)
if __name__=='__main__':
    prog=sys.argv[1] if len(sys.argv)>1 else 'build/tree'
    limit=int(sys.argv[2]) if len(sys.argv)>2 else 9000
    jobs=[(3,1,2),(4,0,2),(3,0,2,2),(3,0,2,3),(3,0,3,3),(3,0,2,4),
          (3,1),(4,0),(3,0),(1,3),(2,2)]
    with ThreadPoolExecutor(11) as pool: list(pool.map(runone,jobs))
