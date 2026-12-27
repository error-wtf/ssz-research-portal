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
const eAngle=A=>Math.PI*A/180;
const eVx=(A,b)=>b*Math.cos(eAngle(A));
const eVy=(A,b)=>b*Math.sin(eAngle(A));
const eClock=b=>Math.sqrt(1-b*b);
const eRad=(u,v,w)=>u*u+v*v+w*w;
const eTime=h=>1/(1-h)+1/(1+h);
 const compute=({
  vx: (x,b)=>[Math.cos(eAngle(x)),b,eVx(x,b)],
  vy: (x,b)=>[Math.sin(eAngle(x)),eVy(x,b),eVy(-x,b)],
  factorD: (x)=>[x*x,1-x*x,eClock(x)],
  speed_sq_rotation_invariant: (x,b)=>[eVx(x,b)**2,eVy(x,b)**2,eVx(x,b)**2+eVy(x,b)**2],
  sphere_invariant_2d: (x,A)=>[eVx(A,x)**2,eVy(A,x)**2,1-x*x],
  sphere_invariant_3d: (x,v,w)=>[eRad(x,v,w),Math.sqrt(1-eRad(x,v,w)),eRad(x,v,w)+Math.sqrt(1-eRad(x,v,w))**2],
  openBallEquivUpperHemisphere: (x)=>[3*x/5,4*x/5,eClock(x)],
  direction_singular_at_zero: (x)=>[Math.cos(eAngle(x)),Math.sin(eAngle(x)),Math.hypot(eVx(x,0)-eVx(0,0),eVy(x,0)-eVy(0,0))],
  preset_relativistic: (x)=>[eClock(x),1/eClock(x),2/(1-x*x)],
  EulerMathematicalClosure: (x,m)=>[Math.sqrt(x*m),Math.sqrt(x/m),Math.sqrt(x*m)*Math.sqrt(x/m)],
  eulerMathematicalClosure_holds: (x)=>[2,eTime(x),eTime(x)-2],
 })[$('chart').dataset.name];
 function draw(){
  const parameters=controls.map(el=>Number(el.value)),x=parameters[0];
  const inset=$('geometry');
  if(inset){
    const params=Object.fromEntries(inset.dataset.keys.split(',').map((key,i)=>[key,parameters[i]]));
    const polar=inset.dataset.mode==='polar';
    const b=params.b??0, angle=params.A??0;
    const radius=params.r??(params.u!==undefined?Math.hypot(params.u,params.v,params.w):b);
    const x0=polar?eVx(angle,b):radius, y0=polar?eVy(angle,b):eClock(radius);
    const xx=155+112*x0, yy=133-112*y0;
    const dir=polar?'<line x1="155" y1="133" x2="'+(155+112*eVx(angle,1))+'" y2="'+(133-112*eVy(angle,1))+'" stroke="#b09af8" stroke-dasharray="4 4"/>':'';
    inset.innerHTML='<g stroke="#486585" fill="none"><path d="M25 133 H285 M155 12 V254"/>'+
      (polar?'<circle cx="155" cy="133" r="112"/>':'<path d="M43 133 A112 112 0 0 1 267 133"/>')+'</g>'+dir+
      '<path d="M155 133 H'+xx+' V'+yy+'" stroke="#ffca68" fill="none" stroke-width="2" stroke-dasharray="5 3"/>'+
      '<path d="M155 133 L'+xx+' '+yy+'" stroke="#78dce8" stroke-width="3"/>'+
      '<circle cx="'+xx+'" cy="'+yy+'" r="5" fill="#fa94ca"/>'+
      '<text x="155" y="275" fill="#eef3fb" text-anchor="middle" font-size="14">'+
       (polar?'(vₓ/c, vᵧ/c)':inset.dataset.label)+' = ('+fmt(x0)+' | '+fmt(y0)+')</text>';
  }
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
