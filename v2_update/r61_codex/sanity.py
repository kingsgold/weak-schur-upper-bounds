"""Small independent replay, for diagnosis before committing a long cold run."""
import audit, json
from controls import *
from forest import replay_all
from deadline_controls import stress
def run():
    negative={}
    print('direct',stress(negative))
    print('controls',controls(negative),pair_controls(negative))
    keys=[(62,5,60,16,60000,1,3,61),(62,5,60,16,60000,3,0,61,61),(6,6,60,16,60000,0,0)]
    for key,edges,counts in replay_all(keys,4):
        job=run_tree(key,TRACE='1')
        require(job.returncode==0,'test tree')
        lines=job.stdout.splitlines()
        row=dict(receipt=lines[-1],attempts=lines[:-1])
        audit.compare(row,edges,counts)
        print('OK',key,counts)
if __name__=='__main__':
    run()
