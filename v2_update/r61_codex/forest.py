"""Canonical DFS from empty roots. Invisible rank reservations share a traversal."""
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
from collections import deque,defaultdict
from time import monotonic
import replay
import gc


def segment(batch, prefix, options):
    width,d,h,tail,limit,a,b=batch[0][:7]
    tasks=[]
    trace={key:[] for key in batch}
    stats={key:[0,0,0,0] for key in batch}
    steps=0
    tests=0
    def walk(keys,s,w,choices,used):
        nonlocal steps,tests
        if len(s)>=h:
            raise RuntimeError(('Python survivor',keys[0],s))
        if steps>=60 or (len(s)==7 and not prefix):
            tasks.append((keys,s,choices))
            for key in keys:
                trace[key].append((s,))
            return
        steps+=1
        for key in keys:
            count=stats[key]
            count[0]+=1
            count[2]=max(count[2],len(s))
        for i in range(min(used+1,width)):
            if not (choices >> i & 1):
                continue
            path=s+chr(65+i)
            v=w+[1<<i]
            newused=max(i+1,used)
            groups=defaultdict(list)
            for key in keys:
                count=stats[key]
                count[1]+=1
                count[3]=max(count[3],i+1)
                trace[key].append(path)
                # Group by the complete visible allocation and total unseen cost.
                visible=tuple(j for j in key[7:] if j<newused)
                groups[(visible,len(key)-7-len(visible))].append(key)
            for (visible,unseen),part in groups.items():
                fixed={1:a,2:b}
                for rank in visible:
                    colour=1<<rank
                    fixed[colour]=fixed.get(colour,0)+1
                if unseen:
                    fixed[1<<width]=unseen
                tests+=1
                try:
                    free=replay.check(v,width,d,fixed,h,tail)
                except replay.Reject:
                    continue
                walk(tuple(part),path,v,free,newused)
    walk(batch,prefix,[0]+[1<<(ord(c)-65) for c in prefix],options,
         ord(max(prefix))-64 if prefix else 0)
    return tasks,trace,stats,tests


def replay_all(keys,workers):
    start=monotonic()
    gc.set_threshold(50000,20,20)
    fragments={q:{} for q in keys}
    totals={q:[0,0,0,0] for q in keys}
    by_root=defaultdict(list)
    for key in keys:
        by_root[key[:7]].append(key)
    pending=deque((tuple(batch),'',1) for batch in by_root.values())
    running={}
    counter=0
    tested=0
    with ProcessPoolExecutor(workers) as pool:
        while pending or running:
            while pending and len(running)<workers*2:
                task=pending.popleft()
                running[pool.submit(segment,*task)]=task
            done,_=wait(running,return_when=FIRST_COMPLETED)
            for job in done:
                batch,s,options=running.pop(job)
                tasks,trace,stats,tests=job.result()
                tested+=tests
                counter+=tests
                pending.extend(tasks)
                for key in batch:
                    if s in fragments[key]:
                        raise ValueError('repeated segment')
                    fragments[key][s]=trace[key]
                    total=totals[key]
                    for i,x in enumerate(stats[key]):
                        total[i]=total[i]+x if i<2 else max(total[i],x)
                    if total[0]>key[4]:
                        raise RuntimeError(('Python node limit',key))
            if counter>=10000 or not (pending or running):
                print('python',sum(v[1] for v in totals.values()),'edges',tested,'tests',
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
