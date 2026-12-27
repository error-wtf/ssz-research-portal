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
const orbN=(q,t)=>1+t*(3*q-2);
const orbF=(q,t)=>orbN(q,t)/(1+6*t);
const orbP=q=>((((192*q-732)*q+1008)*q-640)*q+190)*q-21;
const orbH=q=>2*(1-q)*(1-2*q);
const orbT=q=>(-1+6*q-4*q*q)/(14-39*q+24*q*q);
const orbX=q=>2*q/(1-2*q);
const orbAux=x=>x**4+5*x**3+24*x*x+40*x-40-84/x;
function orbCross(q) {
 const t=orbT(q),F=orbF(q,t);
 return (8*q-6-3*t/(1+6*t))*q*F+2*t*(8-3*q)*(1-q+F)/(1+6*t)**2;
}
 const compute=({
  numerator: (x,t)=>[1,t*(3*x-2),orbN(x,t)],
  rate: (x,t)=>[orbN(x,t),orbF(x,t),x*orbF(x,t)],
  critical_flow_positive: (x)=>[1/(2-3*x),-2*(1-x),orbN(x,1/(2-3*x))],
  critical_flow_strict_mono: (x,k)=>[Math.exp(k*x),k,k*Math.exp(k*x)],
  photon_unique: (x)=>[2/(3*(1+Math.exp(-x))),0.5,2/(3*(1+Math.exp(-x)))-0.5],
  photon_instability: (x,C,v)=>[-4*C*v,-4*C*v/(x*x),0],
  circular_momentum: (x,R)=>[R*R*x,R*R*x/(1-2*x),(1-2*x)*(R*R*x/(1-2*x))],
  iscoP: (x)=>[orbP(x),192*x**5-732*x**4+1008*x**3-640*x**2+190*x-21,0],
  isco_boundary_rational: (x)=>[orbT(x),orbH(x),orbF(x,orbT(x))],
  isco_crossing_polynomial: (x)=>[orbP(x),orbCross(x),4*(x-1)*orbP(x)/(3*x-8)],
  isco_polynomial_unique_root: (x)=>[orbP(x),orbAux(orbX(x))/1000,0],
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
