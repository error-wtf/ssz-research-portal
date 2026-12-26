/* V25: first slider is horizontal coordinate, all others vary the family. */
(() => {
 const $=id=>document.getElementById(id), controls=Array.from(document.querySelectorAll('#visualization input'));
 const fmt=x=>Number(x.toPrecision(6)).toLocaleString('de-DE',{maximumSignificantDigits:6});
 const ink=['#78dce8','#ffcc66','#eb95c2'];
 const labels=JSON.parse($('chart').dataset.labels);
 const svg=(tag,attrs,content='')=>{
   const n=document.createElementNS('http://www.w3.org/2000/svg',tag);
   Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,v)); n.textContent=content; $('chart').append(n);
 };
 const compute=({
  ring_speed: t=>{return [12/(3-t),12/(3+t),t/3];},
  physical_range: t=>{const b=(t-1)/(t+1),q=Math.sqrt(t),D=2*q/(1+t),eta=Math.atanh(b),g=1/Math.sqrt(1-b*b);return [1+b,1-b,b];},
  measured_circle: t=>{const b=(t-1)/(t+1),q=Math.sqrt(t),D=2*q/(1+t),eta=Math.atanh(b),g=1/Math.sqrt(1-b*b);return [b*b,D*D,b*b+D*D];},
  isotropic_ratio: t=>{const b=(t-1)/(t+1),q=Math.sqrt(t),D=2*q/(1+t),eta=Math.atanh(b),g=1/Math.sqrt(1-b*b);return [b===0?1:eta/b,eta,Math.exp(eta)];},
  ratio_circle: t=>{const B=(t*t-1)/(t*t+1),H=2*t/(t*t+1);return [B,H,B*B+H*H];},
  passive_cone: t=>{const b=(t-1)/(t+1),q=Math.sqrt(t),D=2*q/(1+t),eta=Math.atanh(b),g=1/Math.sqrt(1-b*b);return [3/q,q,3/q*q];},
  aberration: t=>{const X=(5*t-3)/(5-3*t),Y=4*Math.sqrt(Math.max(0,1-t*t)/2)/(5-3*t);return [X,Y,X*X+2*Y*Y];},
  flat_clock: t=>{const b=(t-1)/(t+1),q=Math.sqrt(t),D=2*q/(1+t),eta=Math.atanh(b),g=1/Math.sqrt(1-b*b);return [b*b,1-b*b,D*D];},
  clock_factor: t=>{const b=(t-1)/(t+1),q=Math.sqrt(t),D=2*q/(1+t),eta=Math.atanh(b),g=1/Math.sqrt(1-b*b);return [g,D,g*D];},
  golden_times: t=>{const B=(t*t-1)/(t*t+1),H=2*t/(t*t+1);return [B,1/Math.sqrt(5),B-1/Math.sqrt(5)];},
  golden_step: t=>{const r=((1+Math.sqrt(5))/2)**t;return [r,r*Math.cos(t*Math.PI/2),r*Math.sin(t*Math.PI/2)];},
  impact: t=>{const s=Math.sin(t*Math.PI/360),c=Math.cos(t*Math.PI/360);return [s,c,c/s];},
  impact_derivative: t=>{const s=Math.sin(t*Math.PI/360),c=Math.cos(t*Math.PI/360);return [c/s,-1/(s*s),-0.5/(s*s)];},
  rutherford: t=>{const s=Math.sin(t*Math.PI/360),c=Math.cos(t*Math.PI/360);return [c/s,0.5/(s*s),0.25/s**4];},
  inverse_slope: t=>{const h=2*Math.exp(-t);return [3+h,(3+h)*h/Math.sin(t),-2*(3+h)*h];},
  conformal_ambiguity: t=>{return [2*t,5*t,5*t/(2*t)];},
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

// Resolve the portal icon relative to the script on project Pages.
if (document.currentScript && !document.querySelector('link[rel~="icon"]')) {
  const icon = document.createElement('link');
  icon.rel = 'icon';
  icon.href = new URL('../../favicon.ico', document.currentScript.src).href;
  document.head.append(icon);
}
