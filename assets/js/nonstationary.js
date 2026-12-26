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
 const compute=({
  Vec3: (x,w,v)=>[x,w,v],
  dot3: (x,v,w)=>[x*v,1-w,x*v-w+1],
  normSq3: (x,w,v)=>[x*x,w*w+v*v,x*x+w*w+v*v],
  cross3: (x,v,w)=>[w,-x*w,-v],
  dot3_cross3_left: (x,v)=>[x*(1-2*v),-x+2*x*v,x*(1-2*v)-x+2*x*v],
  dot3_cross3_right: (x,w)=>[-x*w,w*x-1+1,-x*w+(w*x-1)+1],
  cross3_anticomm: (x,w)=>[x*w-1,1-w*x,(x*w-1)+(1-w*x)],
  dot3_cross3_cyclic: (x,v)=>[x*v-1,-1+v*x,1-x*v],
  bac_cab: (x,v,w)=>[x*w+1,-(x+v)*w,1-v*w],
  dot3_centrifugal: (x,w)=>[x*w,x*x*w*w,-x*x*w*w],
  coriolis_power_zero: (x,v,w)=>[-2*x*w*v,2*x*v*w,-2*x*w*v+2*x*v*w],
  euler_power_eq_angular_momentum: (x,w,v)=>[w*v,x*w*v,-x*w*v],
  centrifugal_potential_hasDerivAt: (x,w)=>[-x*x*w*w/2,-x*w*w,x*w*w],
  matVec: (x,w,v)=>[x+w,w-v,2*x+v],
  matVec_add: (x,w,v)=>[x+w,x*v-1,x*(1+v)+w-1],
  hasDerivAt_matVec: (x,w,v)=>[x*w,v,x*w+v],
  inertialVel_eq: (x,w,v)=>[1,v+x*w,Math.hypot(1,v+x*w)],
  inertialAcc_eq: (x,w,v,z)=>[z*w,2*x*v,z*w+2*x*v],
  bornGtt: (x,r)=>[x*r,x*x*r*r,1-x*x*r*r],
  bornGtphi: (x,r)=>[-x*r*r,-2*x*r*r,x*r*r],
  bornGphiphi: (x)=>[x,-x*x,-x*x/4],
  born_metric_det_2d: (x,r)=>[-(1-x*x*r*r)*r*r,x*x*r**4,-r*r],
  born_null_sagnac_dt: (x)=>[1/(1-x),1/(1+x),2*Math.PI*(1/(1-x)-1/(1+x))],
  born_clock_rate_eq_D: (x)=>[1-x*x,Math.sqrt(1-x*x),Math.sqrt(1-x*x)**2+x*x],
  sagnac_phase_rate_nonstationary: (x,w)=>[Math.sin(x),4*Math.PI*w*Math.sin(x),4*Math.PI*w*Math.cos(x)],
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
