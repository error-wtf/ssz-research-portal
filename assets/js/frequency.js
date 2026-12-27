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
const frB=(a,b)=>(a-b)/(a+b);
const frG=(a,b)=>(a+b)/(2*Math.sqrt(a*b));
const frD=(a,b)=>2*Math.sqrt(a*b)/(a+b);
const frEta=(a,b)=>Math.log(a/b)/2;
const frQ=(n,m)=>Math.sqrt(n/m);
const frMean=(n,m,f)=>(n+m)/(2*f);
const frProper=(n,m,f)=>Math.sqrt(n*m)/f;
 const compute=({
  RecipDoppler: (x,f)=>[f*x,f/x,f],
  betaRec: (x,b)=>[x/(x+b),b/(x+b),frB(x,b)],
  gammaRec: (x,b)=>[(x+b)/2,Math.sqrt(x*b),frG(x,b)],
  dRec: (x,b)=>[frD(x,b),(Math.sqrt(x)-Math.sqrt(b))**2/(x+b),1],
  rapidityRec: (x,b)=>[Math.log(x/b),frEta(x,b),frEta(b,x)],
  fSum_pos: (x,b)=>[x,b,x+b],
  sqrt_fPlus_fMinus: (x,f)=>[f*x,f/x,Math.sqrt((f*x)*(f/x))],
  gammaRec_eq_div: (x,f)=>[f*x+f/x,2*f,(f*x+f/x)/(2*f)],
  dRec_eq_div: (x,f)=>[f,(f*x+f/x)/2,2*f/(f*x+f/x)],
  artanh_betaRec: (x,b)=>[frB(x,b),Math.atanh(frB(x,b)),frEta(x,b)],
  betaRec_eq_tanh_rapidity: (x,b)=>[frEta(x,b),frB(x,b),Math.tanh(frEta(x,b))],
  dRec_eq_sqrt_one_sub_betaRec_sq: (x,b)=>[1-frB(x,b)**2,frD(x,b),Math.sqrt(1-frB(x,b)**2)],
  gammaRec_eq_cosh_rapidity: (x,b)=>[frEta(x,b),frG(x,b),Math.cosh(frEta(x,b))],
  ofRatio: (x,f)=>[f*x,f/x,x*x],
  betaRec_ofRatio: (x,f)=>[f*x-f/x,f*x+f/x,(x*x-1)/(x*x+1)],
  gammaRec_ofRatio: (x)=>[x/2,1/(2*x),(x*x+1)/(2*x)],
  rapidityRec_ofRatio: (x)=>[Math.log((10*x)/(10/x)),frEta(10*x,10/x),Math.log(x)],
  tickD_pos: (x,m)=>[Math.sqrt(x*m),(x+m)/2,frD(x,m)],
  ofTicks: (x,m,f)=>[frQ(x,m),f*frQ(x,m),f/frQ(x,m)],
  betaRec_ofTicks: (x,m)=>[frB(10*frQ(x,m),10/frQ(x,m)),frB(x,m),frB(10*frQ(x,m),10/frQ(x,m))-frB(x,m)],
  dRec_ofTicks: (x,m)=>[frD(10*frQ(x,m),10/frQ(x,m)),frD(x,m),1-frB(x,m)**2],
  gammaRec_ofTicks: (x,m)=>[frG(10*frQ(x,m),10/frQ(x,m)),frG(x,m),frD(x,m)*frG(10*frQ(x,m),10/frQ(x,m))],
  tickMeanTime: (x,m,f)=>[x/f,m/f,frMean(x,m,f)],
  tickProperTime: (x,m,f)=>[frProper(x,m,f),frMean(x,m,f),frMean(x,m,f)-frProper(x,m,f)],
  tickPhase: (x,m)=>[x,m,Math.sqrt(x*m)],
  tickProperTime_eq_meanTime_div_tickGamma: (x,m,f)=>[frMean(x,m,f),frProper(x,m,f),frMean(x,m,f)/frG(x,m)],
  tickPhase_eq_f0_mul_tickProperTime: (x,n,m)=>[frProper(n,m,x),x*frProper(n,m,x),Math.sqrt(n*m)],
  gammaRec_mul_tickProperTime_eq_tickMeanTime: (x,m,f)=>[frProper(x,m,f),frG(f*frQ(x,m),f/frQ(x,m))*frProper(x,m,f),frMean(x,m,f)],
  DynRecipDoppler: (x,K)=>[Math.exp(x*K),Math.exp(-x*K),Math.exp(x*K)*Math.exp(-x*K)],
  atTime: (x,K)=>[Math.exp(x*K),Math.exp(-x*K),Math.sqrt(Math.exp(x*K)*Math.exp(-x*K))],
  betaDyn: (x,K)=>[Math.exp(x*K)-Math.exp(-x*K),Math.exp(x*K)+Math.exp(-x*K),(Math.exp(x*K)-Math.exp(-x*K))/(Math.exp(x*K)+Math.exp(-x*K))],
  gammaDyn: (x,K)=>[Math.cosh(x*K),1,Math.cosh(x*K)-1],
  dDyn: (x,K)=>[(1/Math.cosh(x*K)),1,1-(1/Math.cosh(x*K))],
  rapidityDyn: (x,K)=>[Math.log(Math.exp(x*K)/Math.exp(-x*K)),(x*K),-(x*K)],
  betaDyn_eq_tanh_rapidityDyn: (x,K)=>[(x*K),(Math.exp(x*K)-Math.exp(-x*K))/(Math.exp(x*K)+Math.exp(-x*K)),(x*K)-Math.tanh(x*K)],
  gammaDyn_eq_cosh_rapidityDyn: (x,K)=>[Math.exp(x*K)/2,Math.exp(-x*K)/2,Math.cosh(x*K)],
  dDyn_eq_inv_gammaDyn: (x,K)=>[(1/Math.cosh(x*K)),Math.cosh(x*K),(1/Math.cosh(x*K))*Math.cosh(x*K)],
  hasDerivAt_betaDyn: (x,K)=>[Math.tanh(x*K),4*K/(Math.exp(x*K)+Math.exp(-x*K))**2,K-4*K/(Math.exp(x*K)+Math.exp(-x*K))**2],
  hasDerivAt_coordAccel: (x,K,C)=>[C*Math.tanh(x*K),K*(1/Math.cosh(x*K))**2,C*K*(1/Math.cosh(x*K))**2],
  hasDerivAt_rapidityDyn: (x,K)=>[K*x*x,2*K*x,-2*K*x],
  sech: (x)=>[Math.cosh(x),1/Math.cosh(x),1],
  sech_sq_eq_one_sub_tanh_sq: (x)=>[Math.tanh(x)**2,1/Math.cosh(x)**2,1],
  hasDerivAt_tanh_chain: (x,K)=>[2*K*x,1/Math.cosh(K*x*x)**2,2*K*x/Math.cosh(K*x*x)**2],
  hasDerivAt_betaDyn_sech: (x,K)=>[K,(1/Math.cosh(x*K))**2,K*(1/Math.cosh(x*K))**2],
  hasDerivAt_coordAccel_sech: (x,K,C)=>[C*K,C*K*(1/Math.cosh(x*K))**2,C*K*(1-(1/Math.cosh(x*K))**2)],
  properTimeIntegrand: (x,K)=>[(1/Math.cosh(x*K)),Math.atan(Math.sinh((x*K)))/K,x],
  properTimeIntegrand_eq: (x,K)=>[Math.exp(x*K)+Math.exp(-x*K),2,2/(Math.exp(x*K)+Math.exp(-x*K))],
  properTimeIntegrand_eq_inv_gammaDyn: (x,K)=>[Math.cosh(x*K),1/Math.cosh(x*K),1-(1/Math.cosh(x*K))],
  integral_properTime_eq: (x,K)=>[x,Math.atan(Math.sinh((x*K)))/K,x-Math.atan(Math.sinh((x*K)))/K],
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
