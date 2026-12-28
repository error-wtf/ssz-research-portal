"""Secondary checks. The archived table is never used by the IVP producer."""
import sys,csv,json
from pathlib import Path
import validated_family as v
from flint import arb as A
from copy import deepcopy

def compare(table,data):
    seen=set()
    for key,r,b,m,f in table:
        # Original csv uses %.10g whereas its source uses 2.7124744254.
        if key=='2.712474425':
            key='2.7124744254'
        assert key not in seen
        seen.add(key)
        st=data[key]
        for group,label,target in [('light','R_over_mu',r),('light','impact_over_mu',b),
                                   ('marginal','R_over_mu',m),('light','Lambda_over_Omega',f)]:
            if target=='not found':
                assert st[group] is None
            else:
                assert st[group] is not None
                delta=A(st[group][label])-A(target)
                assert abs(delta)<A(1)/10**9,(key,label,delta)
    assert seen==set(data)

def reject(fn):
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError('mutation accepted')

if __name__=='__main__':
    data=json.loads(Path('validated_family.json').read_text())
    with open(sys.argv[1]) as f:
        rows=list(csv.reader(f,skipinitialspace=True))[1:]
    compare(rows,data)
    fake=deepcopy(rows)
    fake[1][1]='3'
    reject(lambda:compare(fake,data))
    fake=deepcopy(data)
    fake['4']['light']=fake['1']['light']
    reject(lambda:compare(rows,fake))
    reject(lambda:v.step(A(0),A(0),A(0),A(1)))
    # An independent tighter mesh and different Taylor order for all nonzero inputs.
    v.ORDER=9
    v.H=A(1)/512
    for value,old in data.items():
        if value=='0':
            continue
        new=v.run(A(value),steps=768)
        for group in ('light','marginal'):
            if old[group] is None:
                assert new[group] is None
            else:
                for key in old[group]:
                    assert A(old[group][key]).overlaps(A(new[group][key]))
        for key in ('y_end','p_end'):
            assert A(old[key]).overlaps(A(new[key]))
    print("PASS 10 cases, 3 rejected mutations, 9 refined enclosures")
