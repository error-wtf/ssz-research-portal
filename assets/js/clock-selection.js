/* V26: first slider is horizontal coordinate, all others vary the family. */
(() => {
 const $=id=>document.getElementById(id), controls=Array.from(document.querySelectorAll('#visualization input'));
 const fmt=x=>Number(x.toPrecision(6)).toLocaleString('de-DE',{maximumSignificantDigits:6});
 const ink=['#78dce8','#ffcc66','#eb95c2'];
 const labels=JSON.parse($('chart').dataset.labels);
 const svg=(tag,attrs,content='')=>{
   const n=document.createElementNS('http://www.w3.org/2000/svg',tag);
   Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,v)); n.textContent=content; $('chart').append(n);
 };
const cSech=t=>1/Math.cosh(t);
const cAtt=(t,l)=>Math.exp(-l*Math.tanh(t)**4);
const cLam=(t,l)=>cSech(t)*cAtt(t,l);
const cBeta=(a,b)=>(a-b)/(a+b);
const cRel=(a,b)=>2*Math.sqrt(a*b)/(a+b);
const cSum=(a,b,T)=>Math.sqrt(2*T/(a+b));
const cHarm=(a,b)=>2*a*b/(a+b);
const cDef=(a,b,T)=>cRel(a,b)**2-cSum(a,b,T)**2;
function cProfile(u,w){
 const A=1/(1-u*u), B=1/(1-w*w), W=A+B, m=(A*u+B*w)/W;
 const a=1/(1-u)+1/(1-w), b=1/(1+u)+1/(1+w);
 const P=A*(u-m)**2/W, Q=B*(w-m)**2/W;
 const R=cRel(a,b), S=cSum(a,b,2);
 return {P,Q,R,S,m,V:P+Q,delta:R*R-S*S};
}
 const compute=({
  Dlam: (x,lam)=>[cSech(x),cAtt(x,lam),cLam(x,lam)],
  Dlam_zero_param: (x)=>[cLam(x,0),cAtt(x,0),cLam(x,0)-cSech(x)],
  Dlam_at_zero: (x)=>[cLam(0,x),cLam(1,x),cLam(1,x)-cSech(1)],
  Dlam_pos: (x,mu)=>[cSech(x),cAtt(x,mu),cLam(x,mu)],
  Dlam_even: (x,mu)=>[Math.tanh(x),cLam(x,mu),cLam(-x,mu)],
  Dlam_le_sech: (x,lam)=>[cSech(x),cLam(x,lam),cSech(x)-cLam(x,lam)],
  Dlam_strictly_lt_sech: (x,L)=>[cLam(x,L),cSech(x),cSech(x)-cLam(x,L)],
  Dlam_tendsto_zero: (x,lam)=>[cLam(x,lam),cSech(x),2*Math.exp(-x)],
  Dlam_ne_sech: (x)=>[cLam(1,x),cSech(1),cSech(1)-cLam(1,x)],
  sumS: (x,b)=>[x,b,x+b],
  betaD: (x,b)=>[x/(x+b),b/(x+b),cBeta(x,b)],
  dRel: (x,b)=>[Math.sqrt(x*b),(x+b)/2,cRel(x,b)],
  dSum: (x)=>[x,2*x/5,cSum(4,1,x)],
  tHarm: (x,b)=>[cHarm(x,b),(x+b)/2,(x-b)**2/(2*(x+b))],
  defectV: (x)=>[cRel(4,1)**2,cSum(4,1,x)**2,cDef(4,1,x)],
  zRel: (x,b)=>[cBeta(x,b),cRel(x,b),Math.hypot(cBeta(x,b),cRel(x,b))],
  zSum: (x)=>[cBeta(4,1),cSum(4,1,x),Math.hypot(cBeta(4,1),cSum(4,1,x))],
  betaD_sq_add_dRel_sq: (x,b)=>[cBeta(x,b)**2,cRel(x,b)**2,cBeta(x,b)**2+cRel(x,b)**2],
  dSum_sq: (x)=>[cSum(4,1,x),cSum(4,1,x)**2,2*x/5],
  defectV_eq_harmonic_diff: (x)=>[cHarm(4,1)-x,cDef(4,1,x),2*(cHarm(4,1)-x)/5],
  betaD_sq_add_dSum_sq: (x)=>[cBeta(4,1)**2,cSum(4,1,x)**2,1-cDef(4,1,x)],
  dRel_eq_dSum_iff_tHarm_eq: (x)=>[cRel(4,1),cSum(4,1,x),cRel(4,1)-cSum(4,1,x)],
  zRel_normSq: (x,b)=>[cBeta(x,b),cRel(x,b),cBeta(x,b)**2+cRel(x,b)**2],
  zSum_normSq: (x)=>[cBeta(4,1)**2+cSum(4,1,x)**2,1,cDef(4,1,x)],
  zRel_eq_zSum_iff_tHarm_eq: (x)=>[cRel(4,1),cSum(4,1,x),Math.abs(cRel(4,1)-cSum(4,1,x))],
  defectV_neg_counterexample: (x)=>[cRel(1,1)**2,cSum(1,1,x)**2,cDef(1,1,x)],
  seg_defectV_eq_normalized_variance: (x,w)=>[cProfile(x,w).m,cProfile(x,w).delta,cProfile(x,w).V],
  seg_defectV_nonneg: (x,w)=>[cProfile(x,w).P,cProfile(x,w).Q,cProfile(x,w).V],
  seg_defectV_lt_one: (x,w)=>[cProfile(x,w).m**2,cProfile(x,w).S**2,1-cProfile(x,w).V],
  seg_dSum_le_dRel: (x,w)=>[cProfile(x,w).S,cProfile(x,w).R,cProfile(x,w).R-cProfile(x,w).S],
 })[$('chart').dataset.name];
 function draw(){
  const parameters=controls.map(el=>Number(el.value)),x=parameters[0];
  const calc=t=>compute(t,...parameters.slice(1));
  controls.forEach((c,i)=>c.nextElementSibling.textContent=fmt(parameters[i]));
  const first=controls[0], a=Number(first.min), b=Number(first.max);
  const discrete=first.step==='1', n=discrete?b-a:240;
  const samples=Array.from({length:n+1},(_,i)=>calc(a+i*(b-a)/n));
  const active=calc(x), all=samples.flat().concat(active);
  const lower=Math.min(0,...all),upper=Math.max(0,...all),span=upper-lower||1;
  const X=t=>86+480*(t-a)/(b-a),Y=t=>218-188*(t-lower)/span;
  $('chart').replaceChildren();
  for(let i=0;i<5;i++){
    const v=lower+i*span/4,y=Y(v);
    svg('line',{x1:86,x2:566,y1:y,y2:y,stroke:v===0?'#9aaabd':'#2e425b'});
    svg('text',{x:76,y:y+5,'text-anchor':'end',fill:'#e8edf7','font-size':14},fmt(v));
  }
  for(const t of [a,(a+b)/2,b]) svg('text',{x:X(t),y:243,fill:'#e8edf7','text-anchor':'middle'},fmt(t));
  svg('line',{x1:X(x),x2:X(x),y1:25,y2:222,stroke:'#e8edf7','stroke-dasharray':'4 4'});
  $('readings').replaceChildren();
  active.forEach((v,j)=>{
    if(discrete) samples.forEach((row,i)=>svg('circle',{cx:X(a+i),cy:Y(row[j]),r:5-j,fill:ink[j]}));
    else svg('polyline',{points:samples.map((r,i)=>(86+480*i/n)+','+Y(r[j])).join(' '),fill:'none',stroke:ink[j],'stroke-width':3,'stroke-dasharray':['none','9 5','3 5'][j]});
    svg('circle',{cx:X(x),cy:Y(v),r:8-2*j,stroke:ink[j],fill:'none','stroke-width':2});
    const p=document.createElement('div'); p.style.color=ink[j];p.textContent=labels[j]+' = '+fmt(v); $('readings').append(p);
  });
 }
 controls.forEach(c=>c.oninput=draw);
 $('reset').onclick=()=>{controls.forEach(c=>c.value=c.defaultValue);draw()};
 const steps=document.querySelectorAll('[data-step]');
 function show(i){
  $('counter').textContent=(i+1)+' / '+steps.length;
  steps.forEach((s,j)=>s.hidden=i!==j);
  $('prev').disabled=i===0;
  $('next').disabled=i===steps.length-1;
  $('prev').onclick=()=>show(i-1);
  $('next').onclick=()=>show(i+1);
 }
 show(0);
 draw();
})();
