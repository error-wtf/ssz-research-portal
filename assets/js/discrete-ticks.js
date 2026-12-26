/* V14: first slider is horizontal coordinate, all others vary the family. */
(() => {
 const $=id=>document.getElementById(id), controls=Array.from(document.querySelectorAll('#visualization input'));
 const fmt=x=>Number(x.toPrecision(6)).toLocaleString('de-DE',{maximumSignificantDigits:6});
 const ink=['#78dce8','#ffcc66','#eb95c2'];
 const labels=JSON.parse($('chart').dataset.labels);
 const svg=(tag,attrs,content='')=>{
   const n=document.createElementNS('http://www.w3.org/2000/svg',tag);
   Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,v)); n.textContent=content; $('chart').append(n);
 };
const tickB=(a,b)=>(a-b)/(a+b);
const tickD=(a,b)=>2*Math.sqrt(a*b)/(a+b);
const tickGcd=(a,b)=>b===0?a:tickGcd(b,a%b);
const tickApprox=(N,y)=>2*Math.min(N-1,Math.max(1,Math.round(N*(100+y)/200)))/N-1;
 const compute=({
  tickBeta: (x,b)=>[x/(x+b),b/(x+b),tickB(x,b)],
  tickD: (x,b)=>[Math.sqrt(x*b),(x+b)/2,tickD(x,b)],
  tickGamma: (x,b)=>[Math.sqrt(x/b)/2,Math.sqrt(b/x)/2,1/tickD(x,b)],
  add_pos_cast: (x,z)=>[x,z,x+z],
  mul_pos_cast: (x,b)=>[x*b,Math.sqrt(x*b),x*b-1],
  tickBeta_indep_tau: (x,a,b)=>[(a-b)*x/10,(a+b)*x/10,(a*x-b*x)/(a*x+b*x)],
  tickD_indep_tau: (x,a,b)=>[2*Math.sqrt(a*x*b*x)/10,(a+b)*x/10,2*Math.sqrt(a*x*b*x)/(a*x+b*x)],
  tickGamma_indep_tau: (x,a,b)=>[(a+b)*x/10,2*Math.sqrt(a*x*b*x)/10,(a*x+b*x)/(2*Math.sqrt(a*x*b*x))],
  tick_unit_circle: (x,b)=>[tickB(x,b)**2,tickD(x,b)**2,tickB(x,b)**2+tickD(x,b)**2],
  abs_tickBeta_lt_one: (x,b)=>[2*b/(x+b),2*x/(x+b),2*Math.min(x,b)/(x+b)],
  tickD_mul_tickGamma: (x,b)=>[tickD(x,b),1/tickD(x,b),tickD(x,b)*(1/tickD(x,b))],
  tickBeta_div_factor: (x,p,m)=>[tickB(x*p,x*m),tickB(p,m),tickB(x*p,x*m)-tickB(p,m)],
  tickD_div_factor: (x,p,m)=>[Math.sqrt(x*p*x*m),Math.sqrt(p*m),tickD(x*p,x*m)],
  canonical_gcd_reduction: (x,b)=>[tickGcd(x,b),x/tickGcd(x,b),b/tickGcd(x,b)],
  fixed_budget_level_count: (x)=>[x,x-1,2],
  fixed_budget_step: (x)=>[tickB(x,10-x),tickB(x+1,9-x),tickB(x+1,9-x)-tickB(x,10-x)],
  fixed_budget_max_beta: (x)=>[tickB(x-1,1),2/x,1],
  fixed_budget_rest_iff_even: (x)=>[2*Math.floor(x/2)/x-1,2*Math.ceil(x/2)/x-1,2*(x%2)/x],
  tickBeta_dense_in_open_unit_interval: (x,y)=>[y/100,tickApprox(x,y),Math.abs(tickApprox(x,y)-y/100)],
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
  steps.forEach((s,j)=>s.hidden=i!==j);
  $('prev').disabled=i===0;
  $('next').disabled=i===steps.length-1;
  $('prev').onclick=()=>show(i-1);
  $('next').onclick=()=>show(i+1);
 }
 show(0);
 draw();
})();
