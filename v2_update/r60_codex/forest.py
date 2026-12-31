"""Independent canonical DFS. Only Python constructs and schedules continuations."""
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
from collections import deque
from time import monotonic
import replay
import gc


def segment(key, prefix, options):
    width, d, h, tail, limit, a, b, *reserved = key
    fixed = {1:a,2:b}
    for rank in set(reserved):
        fixed[1<<rank]=reserved.count(rank)
    tasks = []
    trace = []
    stats = [0,0,0,0]
    def walk(s, w, choices, used):
        if stats[0] >= 100 or (len(s)==7 and not prefix):
            tasks.append((key,s,choices))
            trace.append((s,))
            return
        if len(s)>=h:
            raise RuntimeError(('Python survivor',key,s))
        stats[0]+=1
        stats[2]=max(stats[2],len(s))
        for i in range(min(used+1,width)):
            if not (choices >> i & 1):
                continue
            path = s+chr(65+i)
            stats[1]+=1
            stats[3]=max(stats[3],i+1)
            trace.append(path)
            v=w+[1<<i]
            try:
                free=replay.check(v,width,d,fixed,h,tail)
            except replay.Reject:
                continue
            walk(path,v,free,max(used,i+1))
    walk(prefix,[0]+[1<<(ord(c)-65) for c in prefix],options,
         ord(max(prefix))-64 if prefix else 0)
    return tasks,trace,stats


def replay_all(keys, workers):
    # Each segment stops at a live node and delegates the complete subtree.
    # Only the call stack is encoded in tuples. No trace is read as input.
    start=monotonic()
    # Cut tables are short-lived. Avoid tracing the immutable candidate cache on every row.
    gc.set_threshold(50000,20,20)
    fragments={q:{} for q in keys}
    totals={q:[0,0,0,0] for q in keys}
    pending=deque((key,'',1) for key in keys)
    running={}
    counter=0
    with ProcessPoolExecutor(workers) as pool:
        while pending or running:
            while pending and len(running)<workers*2:
                task=pending.popleft()
                running[pool.submit(segment,*task)]=task
            done,_=wait(running, return_when=FIRST_COMPLETED)
            for job in done:
                key,s,options=running.pop(job)
                tasks,trace,stats=job.result()
                pending.extend(tasks)
                if s in fragments[key]:
                    raise ValueError('repeated segment')
                fragments[key][s]=trace
                total=totals[key]
                for i,x in enumerate(stats):
                    total[i]=total[i]+x if i<2 else max(total[i],x)
                if total[0]>key[4]:
                    raise RuntimeError(('Python node limit',key))
                counter+=stats[1]
            if counter>=10000:
                print('python',sum(v[1] for v in totals.values()),'edges',
                      round(monotonic()-start,1),'seconds',flush=True)
                counter=0

    def assemble(key,s):
        for item in fragments[key].pop(s):
            if isinstance(item,str):
                yield item
            else:
                yield from assemble(key,item[0])
    for key in keys:
        path=list(assemble(key,''))
        if fragments[key] or len(path)!=totals[key][1]:
            raise ValueError('missing segment')
        yield key,path,tuple(totals[key])
