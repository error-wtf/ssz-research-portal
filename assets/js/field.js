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
const fldFlow=(q,b)=>q*(1+b*b*(3*q-2))/(1+6*b*b);
const fldCurv=q=>4*((2*q*q-q)**2+2*(q*(1-q))**2+(1-(1-q)**2)**2);
const fldOrbit=t=>2*Math.exp(t)/3;
const fldEnergy=t=>4*(Math.exp(t)-1)/9;
 const compute=({
  reconstruction: (x)=>[x,x*x,1/(x*x*x)],
  areal_jet: (x)=>[1-2*(x-x*x)+3*(x-x*x)**2,1-2*x+5*x*x,x**3*(3*x-6)],
  isotropic_jet: (x)=>[1-2*x,2*x*x,1-2*x+2*x*x],
  perihelion_factors: (x)=>[(4-x)/3,0.5,1],
  flow: (x,b)=>[x*(1+b*b*(3*x-2)),1+6*b*b,fldFlow(x,b)],
  flux_reduction: (x,b)=>[fldFlow(x,b),(x-fldFlow(x,b))*(1+2*b*b)-4*b*b*(x*(1-x)+fldFlow(x,b)),x*x*b*b],
  log_rate: (x,b)=>[1-x,fldFlow(x,b)/x,(2-x+b*b*(4-3*x))/(1+6*b*b)],
  escape: (x,b)=>[fldFlow(x/3,b),x/(3*(1+6*b*b)),0],
  slope: (x)=>[fldOrbit(x),2/3,fldOrbit(x)-2/3],
  unbounded: (x,c)=>[c*x+x*x,c*x,2],
  barrier: (x)=>[fldOrbit(x),4*Math.exp(x)/9,fldEnergy(x)],
  no_throat: (x,D)=>[1/(3*D),(1-x)/D,(2/3-x)/D],
  curvature: (x)=>[4*((2*(x/3)**2-x/3)**2+2*(x/3*(1-x/3))**2),4*(1-(1-x/3)**2)**2,fldCurv(x/3)],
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
