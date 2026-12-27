"""Finite exact checks and continuous quadrature. Supply a beweise checkout argument."""
import datetime, hashlib, itertools, json, math, re, sys
from fractions import Fraction as F
from pathlib import Path

src=Path(sys.argv[1])/'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/SagnacTraversalVariance.lean'
decls=re.findall(r'^(?:(?:noncomputable|private) )?(def|lemma|theorem) (\w+)',src.read_text(),re.M)
results={n:dict(kind=k,module=src.stem,checks=0,maxScaledError=0,failures=[]) for k,n in decls}
assert len(results)==45
betas=tuple(map(F,['-999999/1000000','-4/5','-1/4','0','1/4','3/5','999999/1000000']))
speeds=tuple(map(F,['1/100','1','3','299792458']))
extended=(*betas,F(-2),F(-1),F(1),F(2))
profiles=[[(1,0)],[(1,'-2/3'),(5,'-2/3')],[(1,'3/5'),(1,'-3/5')],
          [(1,'-9999/10000'),(1,'9999/10000')],[(1,'1/3'),(7,'-1/4'),(2,'2/3')],
          [('1/3','3/5'),('4/7','-2/5'),('1/2','1/4')]]
atomic=profiles+[[(2,'1/4'),(3,'1/4'),(0,'-1/2')],[(0,0)],[]]
signed=[[],[(0,0)],[(1,'2/3'),(-1,'-2/3')],[(-1,'1/4'),(3,'-1/4')]]
slopes=(-0.8,-0.1,0,0.3,0.9)
steps=4096
tol=1e-10
inputs=dict(betas=betas,speeds=speeds,extended=extended,profiles=profiles,atomic=atomic,
            signed=signed,continuous='beta(x)=u*x on [0,1] with Lebesgue measure and c=1',
            slopes=slopes,simpsonN=steps,scaledTolerance=tol)

def check(name,key,got,want=True):
    row=results[name]
    row['checks']+=1
    if isinstance(got,float):
        error=abs(got-want)/max(1,abs(want))
        row['maxScaledError']=max(error,row['maxScaledError'])
        ok=error<=tol
    else:
        ok=got==want
    if not ok:
        row['failures'].append(dict(inputs=key,actual=str(got),expected=str(want)))

def div(a,b):
    return F(a,b) if b else F(0)

def weight(b):
    return div(1,1-b*b)

def directed(profile,c):
    return tuple(sum((div(l,c*(1-sign*b)) for l,b in profile),F(0)) for sign in [1,-1])

def data(profile,c):
    p,m=directed(profile,c)
    length=sum((l for l,b in profile),F(0))
    w=sum((l*weight(b) for l,b in profile),F(0))
    wb=sum((l*weight(b)*b for l,b in profile),F(0))
    v=div(p-m,p+m)
    harmonic=div(2*p*m,p+m)
    return p,m,length,w,wb,v,harmonic

for b in betas:
    w=weight(b)
    check('weight',b,w,F(1,(1-b)*(1+b)))
    check('one_sub_sq_pos',b,1-b*b>0)
    check('weight_pos',b,w>0)
    check('weight_ge_one',b,w>=1)
    check('sum_recip_eq',b,1/(1-b)+1/(1+b),2*w)
    check('diff_recip_eq',b,1/(1-b)-1/(1+b),2*w*b)
    check('weight_mul_one_sub_sq',b,w*(1-b*b),1)

for mode,raw in [('seg',profiles),('signed',signed),('int',atomic)]:
    for idx,rows in enumerate(raw):
        profile=[(F(l),F(b)) for l,b in rows]
        for c in ((*speeds,F(-2)) if mode=='signed' else speeds):
            key=(mode,idx,c)
            p,m,length,w,wb,v,harmonic=data(profile,c)
            prefix='seg' if mode=='signed' else mode
            check(prefix+'TPlus_add_'+prefix+'TMinus',key,p+m,2*w/c)
            check(prefix+'TPlus_sub_'+prefix+'TMinus',key,p-m,2*wb/c)
            if c>0:
                check(('integral_' if mode=='int' else '')+'betaEff_eq_weighted_avg',key,v,div(wb,w))
            if mode=='signed':
                continue
            check(prefix+'TPlus',key,p,(w+wb)/c)
            check(prefix+'TMinus',key,m,(w-wb)/c)
            check(prefix+'W',key,w,c*(p+m)/2)
            check(prefix+'WB',key,wb,c*(p-m)/2)
            check(prefix+'THarmonic',key,harmonic,div(2,div(1,p)+div(1,m)))
            check(prefix+'BetaEff',key,v,2*p/(p+m)-1 if p+m else F(0))
            if mode=='int':
                # Absolute integrals dominated by a constant times the integrable weight.
                check('integrable_inv_sub',key,sum(l*abs(1/(c*(1-b))) for l,b in profile)<=2*w/c)
                check('integrable_inv_add',key,sum(l*abs(1/(c*(1+b))) for l,b in profile)<=2*w/c)
                check('integrable_weight_mul_beta',key,sum(l*weight(b)*abs(b) for l,b in profile)<=w)
                check('integrable_weight_mul_sq',key,sum(l*weight(b)*b*b for l,b in profile)<=w)
            if not length:
                continue
            check(prefix+'W_pos',key,w>0)
            if mode=='seg':
                check('segLength',key,length,w-sum(l*weight(b)*b*b for l,b in profile))
                check('segTPlus_pos',key,p>0)
                check('segTMinus_pos',key,m>0)
                d=2*math.sqrt(p*m)/float(p+m)
                check('segDEff',key,d,math.sqrt(1-v*v))
                check('effective_unit_circle',key,v*v+4*p*m/(p+m)**2,1)
                check('segTHarmonic_eq_W_mul',key,harmonic,w*(1-v*v)/c)
            variance=sum(l*weight(b)*(b-v)**2 for l,b in profile)/c
            stem=('integral_' if mode=='int' else '')+'harmonic_time_'
            check(stem+'sub_rest_eq_variance',key,harmonic-length/c,variance)
            check(stem+'ge_rest',key,harmonic>=length/c)
            check(stem+('eq_rest_iff_ae_const' if mode=='int' else 'eq_rest_iff_const'),
                  key,harmonic==length/c,all(b==v for l,b in profile if l>0))

for b,c in itertools.product(extended,(*speeds,F(0),F(-3))):
    if b==0:
        continue
    profile=[(F(1),b),(F(1),-b)]
    check('distinct_profiles_same_traversal_times',(b,c),
          profile!=profile[::-1] and directed(profile,c)==directed(profile[::-1],c))
    if abs(b)<1 and c>0:
        p,m,length,w,wb,v,harmonic=data(profile,c)
        check('two_seg_zero_beta_eff_counterexample',(b,c),
              (v,4*p*m/(p+m)**2,harmonic,harmonic>2/c),(0,1,2/c/(1-b*b),True))

def integrate(f):
    return math.fsum((1 if j in (0,steps) else 4 if j%2 else 2)*f(j/steps)
                     for j in range(steps+1))/(3*steps)

for u in slopes:
    key=('continuous',u)
    p=integrate(lambda x:1/(1-u*x))
    m=integrate(lambda x:1/(1+u*x))
    w=integrate(lambda x:1/(1-(u*x)**2))
    wb=integrate(lambda x:u*x/(1-(u*x)**2))
    h=2*p*m/(p+m)
    v=(p-m)/(p+m)
    check('intTPlus',key,p,-math.log1p(-u)/u if u else 1)
    check('intTMinus',key,m,math.log1p(u)/u if u else 1)
    check('intW',key,w,math.atanh(u)/u if u else 1)
    check('intWB',key,wb,-math.log1p(-u*u)/(2*u) if u else 0)
    check('intTHarmonic',key,h,w*(1-v*v))
    check('intBetaEff',key,v,wb/w)
    check('integral_harmonic_time_sub_rest_eq_variance',key,h-1,integrate(lambda x:(u*x-v)**2/(1-(u*x)**2)))
    check('integral_harmonic_time_ge_rest',key,h>=1-tol)
    check('integral_harmonic_time_eq_rest_iff_ae_const',key,abs(h-1)<=tol,u==0)

null_profile=[(F(1),F(0)),(F(0),F(1,2))]
negative={
    'unit beta gives zero totalized weight':weight(F(1))==0,
    'superluminal beta reverses weight sign':weight(F(2))<0,
    'empty profile loses strict positivity':directed([],F(1))==(0,0),
    'zero c collapses times':directed([(F(1),F(0))],F(0))==(0,0),
    'negative length reverses traversal time':directed([(F(-1),F(0))],F(1))[0]<0,
    'zero beta removes strict harmonic delay':data([(F(1),F(0))]*2,F(1))[-1]==2,
    'pointwise constancy fails on a zero mass atom':data(null_profile,F(1))[-1]==1 and null_profile[0][1]!=null_profile[1][1],
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256=sha(src),scriptSha256=sha(Path(__file__)),inputs=inputs,
    scope='Rational finite and atomic checks. Lean zero division is totalized. Continuous affine profiles use Simpson quadrature. These samples do not prove general integrability or almost-everywhere equivalence.',
    results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
