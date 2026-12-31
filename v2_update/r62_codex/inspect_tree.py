"""Cold structural pass over a pair of independently generated preorder tapes."""
from collections import Counter

class Invalid(ValueError):
    pass

def require(test,description):
    if not test:
        raise Invalid(description)

def walk(left,right,k,D,H,prefix=""):
    require(type(k) is int and type(D) is int and type(H) is int,'integer parameters')
    require(2<=k<=11 and 0<=D and 1<=H<=126,'range')
    b=2
    for h in range(1,k):
        b=h*b+2
    N=k*b-D
    require(N>=2*H,'tail overlap')
    require(left==right,'edge disagreement')
    offset=nodes=peak=depth=0
    tags=Counter()
    levels=Counter()
    def visit(groups,n):
        nonlocal offset,nodes,depth,peak
        require(n<H,'open horizon')
        nodes+=1
        levels[n]+=1
        depth=max(n,depth)
        peak=max(peak,len(groups))
        for i in range(len(groups)+(len(groups)<k)):
            if n<len(prefix) and i!=ord(prefix[n])-65:
                continue
            g=groups[i] if i<len(groups) else frozenset()
            if any(x<n+1-x and n+1-x in g for x in g):
                continue
            require(offset<len(left),'missing child')
            reason=left[offset]
            offset+=1
            require(reason in (0,2,3,4),'illegal tag')
            tags[reason]+=1
            if reason==0:
                visit(groups[:i]+(g|{n+1},)+groups[i+1:],n+1)
    visit((),0)
    require(offset==len(left),'trailing data')
    require(nodes==1+tags[0],'node accounting')
    require(not prefix or depth>=len(prefix),"seed lost")
    return dict(k=k,D=D,H=H,N=N,condition=prefix,nodes=nodes,edges=offset,depth=depth,
        peak=peak,tags=[tags[i] for i in range(5)],levels=[levels[i] for i in range(depth+1)])

def fault_cases(tape,k,D,H,prefix=""):
    cases={}
    def attempt(name,first,other=None,params=None):
        try:
            walk(first,first if other is None else other,*(params or (k,D,H)),prefix=prefix)
        except Invalid as err:
            cases[name]=str(err)
        else:
            raise Invalid('accepted '+name)
    attempt('empty',b'')
    attempt('omit_last',tape[:-1])
    attempt('drop_half',tape[:len(tape)//2])
    attempt('extra_leaf',tape+bytes([2]))
    attempt('duplicate_tree',tape+tape)
    attempt('unrecognized_cut',bytes([255])+tape[1:])
    attempt('change_expansion',bytes([2])+tape[1:])
    attempt('short_horizon',tape,params=(k,D,1))
    attempt('fractional_k',tape,params=(float(k),D,H))
    attempt('invalid_budget',tape,params=(k,-1,H))
    attempt('tail_overlap',tape,params=(2,0,8))
    for i,p in enumerate((0,len(tape)//2,len(tape)-1)):
        bad=tape[:p]+bytes([(tape[p]+1)%5])+tape[p+1:]
        attempt('tamper_left_'+str(i),bad,tape)
        attempt('tamper_right_'+str(i),tape,bad)
    attempt('reverse',tape,tape[::-1])
    return cases
