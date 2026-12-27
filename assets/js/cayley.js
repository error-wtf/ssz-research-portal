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
const cyB=(a,b)=>(a-b)/(a+b);
const cyD=(a,b)=>2*Math.sqrt(a*b)/(a+b);
const cyT=(a,b)=>Math.sqrt(a*b);
const cyQ=(a,b)=>Math.sqrt(a/b);
const cyX=q=>(q*q-1)/(q*q+1);
const cyY=q=>2*q/(q*q+1);
const cyAngle=e=>2*Math.atan(Math.exp(-e));
const cyCot=t=>1/Math.tan(t/2);
const cyInv=(u,v)=>2*v/((u-1)**2+v*v);
const cyInvIm=(u,v)=>(u*u+v*v-1)/((u-1)**2+v*v);
 const sech=t=>1/Math.cosh(t),height=t=>Math.sqrt(1-t*t),circ=t=>2*Math.tanh(t)*sech(t)**2;
 const slope=(f,t)=>(f(t+.001)-f(t-.001))/.002;
 const gold=(1+Math.sqrt(5))/2,rad=(t,R)=>R*gold**t;
 const comp=(t,u)=>2*Math.atan(Math.tan(t/2)*Math.tan(u/2));
 const compute=({
  beta: (x,b)=>[x/(x+b),b/(x+b),cyB(x,b)],
  clockD: (x,b)=>[cyT(x,b),(x+b)/2,cyD(x,b)],
  ratioQ: (x,b)=>[x/b,cyQ(x,b),cyQ(b,x)],
  scaleT: (x,b)=>[x,b,cyT(x,b)],
  rapidity: (x)=>[Math.log(x),Math.log(1/x),Math.log(x*x)],
  eulerAngle: (x)=>[cyAngle(x)/2,cyAngle(x),Math.PI-cyAngle(x)],
  cayleyZ: (x)=>[cyX(x),cyY(x),Math.hypot(cyX(x),cyY(x))],
  invCayley: (x)=>[Math.cos(x),Math.sin(x),cyInv(Math.cos(x),Math.sin(x))],
  eulerZ: (x,b)=>[cyB(x,b),cyD(x,b),Math.atan2(cyD(x,b),cyB(x,b))],
  beta_sq_add_clockD_sq: (x,b)=>[cyB(x,b)**2,cyD(x,b)**2,cyB(x,b)**2+cyD(x,b)**2],
  ratioQ_pos: (x,b)=>[x/b,cyQ(x,b),0],
  scaleT_pos: (x,b)=>[Math.min(x,b),cyT(x,b),Math.max(x,b)],
  beta_eq_ratioQ: (x,b)=>[cyB(x,b),cyX(cyQ(x,b)),cyB(x,b)-cyX(cyQ(x,b))],
  clockD_eq_ratioQ: (x,b)=>[cyD(x,b),cyY(cyQ(x,b)),cyY(1/cyQ(x,b))],
  scale_mul_ratioQ: (x,b)=>[cyT(x,b),cyQ(x,b),cyT(x,b)*cyQ(x,b)],
  scale_div_ratioQ: (x,b)=>[cyT(x,b),1/cyQ(x,b),cyT(x,b)/cyQ(x,b)],
  eulerZ_eq_cayleyZ: (x,b)=>[cyB(x,b),cyY(cyQ(x,b)),Math.hypot(cyB(x,b)-cyX(cyQ(x,b)),cyD(x,b)-cyY(cyQ(x,b)))],
  invCayley_cayleyZ: (x)=>[x,cyInv(cyX(x),cyY(x)),cyInvIm(cyX(x),cyY(x))],
  cayleyZ_norm_eq_one: (x)=>[Math.hypot(x,1),Math.hypot(x,-1),Math.hypot(cyX(x),cyY(x))],
  cayleyZ_im_pos: (x)=>[cyX(x),cyY(x),0],
  eulerAngle_mem_Ioo: (x)=>[cyAngle(x),Math.PI-cyAngle(x),Math.PI],
  cos_eulerAngle: (x)=>[Math.cos(cyAngle(x)),Math.tanh(x),Math.cos(cyAngle(x))-Math.tanh(x)],
  sin_eulerAngle: (x)=>[Math.sin(cyAngle(x)),1/Math.cosh(x),Math.sin(cyAngle(x))*Math.cosh(x)],
  exp_I_eulerAngle: (x)=>[Math.cos(cyAngle(x)),cyY(Math.exp(x)),Math.hypot(Math.cos(cyAngle(x))-cyX(Math.exp(x)),Math.sin(cyAngle(x))-cyY(Math.exp(x)))],
  eulerAngle_neg: (x)=>[cyAngle(x),cyAngle(-x),cyAngle(x)+cyAngle(-x)],
  cot_half_eulerAngle: (x)=>[Math.tan(cyAngle(x)/2),cyCot(cyAngle(x)),Math.exp(x)],
  log_cot_half_eulerAngle: (x)=>[x,Math.log(cyCot(cyAngle(x))),Math.log(cyCot(cyAngle(x)))-x],
  timesEquivScaleRatio: (x,T)=>[T*x,T/x,Math.sqrt((T*x)*(T/x))],
  ratioEquivRapidity: (x)=>[x,Math.log(x),Math.exp(Math.log(x))],
  rapidityEquivEulerAngle: (x)=>[x,Math.log(cyCot(x)),cyAngle(Math.log(cyCot(x)))],
  hasDerivAt_beta_rapidity: (x)=>[Math.tanh(x),sech(x)**2,slope(Math.tanh,x)],
  hasDerivAt_clockD_rapidity: (x)=>[sech(x),-Math.tanh(x)*sech(x),slope(sech,x)],
  hasDerivAt_eulerAngle_rapidity: (x)=>[cyAngle(x),-sech(x),slope(cyAngle,x)],
  hasDerivAt_eulerAngle_beta: (x)=>[Math.acos(x),-1/height(x),slope(Math.acos,x)],
  hasDerivAt_rapidity_beta: (x)=>[Math.atanh(x),1/(1-x*x),slope(Math.atanh,x)],
  hasDerivAt_clockD_beta: (x)=>[height(x),-x/height(x),slope(height,x)],
  hasDerivAt_circle_invariant: (x)=>[circ(x),-circ(x),circ(x)-circ(x)],
  hasDerivAt_lightcone_invariant: (x)=>[Math.exp(x),Math.exp(-x),Math.exp(x)*Math.exp(-x)],
  genJ: (x,Y)=>[-Y,x,-x*Y+Y*x],
  genK: (x,Y)=>[-Y,-x,Y*Y-x*x],
  genJ_sq: (x,Y)=>[x,-Y,-x],
  genK_sq: (x,Y)=>[x,-Y,x],
  genJ_not_similar_genK: (x)=>[-x,x,-2*x],
  complex_cos_I_mul: (x)=>[Math.exp(-x)/2,Math.exp(x)/2,Math.cosh(x)],
  complex_sin_I_mul: (x)=>[Math.exp(x)/2,-Math.exp(-x)/2,Math.sinh(x)],
  goldenSpiral: (x,R)=>[rad(x,R)*Math.cos(x*Math.PI/2),rad(x,R)*Math.sin(x*Math.PI/2),rad(x,R)],
  goldenSpiral_quarter: (x,R)=>[rad(x,R),rad(x+1,R),gold*rad(x,R)],
  goldenSpiral_norm: (x,R)=>[Math.hypot(rad(x,R)*Math.cos(x*Math.PI/2),rad(x,R)*Math.sin(x*Math.PI/2)),rad(x,R),R],
  unit_circle_proj_not_injective: (x)=>[Math.cos(x*Math.PI/2),Math.cos((x+4)*Math.PI/2),Math.hypot(Math.cos(x*Math.PI/2)-Math.cos((x+4)*Math.PI/2),Math.sin(x*Math.PI/2)-Math.sin((x+4)*Math.PI/2))],
  goldenSpiral_injective: (x,R)=>[rad(x,R),rad(x+4,R),rad(x+4,R)-rad(x,R)],
  golden_step_one: (x)=>[cyX(x),cyY(x),cyY(x)-2*cyX(x)],
  eulerComp: (x,U)=>[x,U,comp(x,U)],
  eulerComp_identity: (x)=>[x,comp(x,Math.PI/2),comp(x,Math.PI/2)-x],
  eulerComp_inverse: (x)=>[x,Math.PI-x,comp(x,Math.PI-x)],
  eulerComp_ne_add: (x)=>[comp(x,Math.PI/2),x+Math.PI/2,x+Math.PI/2-comp(x,Math.PI/2)],
 })[$('chart').dataset.name];
 function draw(){
  const parameters=controls.map(el=>Number(el.value)),x=parameters[0];
  const plane=$('plane');
  if(plane){
    const spiral=plane.dataset.mode==='spiral', phase=plane.dataset.mode==='phase';
    const coord=t=>{
      if(spiral||phase){
        const radius=spiral?rad(t,parameters[1]):1;
        return [radius*Math.cos(t*Math.PI/2),radius*Math.sin(t*Math.PI/2)];
      }
      const q=plane.dataset.mode==='times'?cyQ(t,parameters[1]):t;
      return [cyX(q),cyY(q)];
    };
    const scale=spiral?100/rad(4,parameters[1]):100;
    const project=t=>{const [u,v]=coord(t);return [150+u*scale,118-v*scale]};
    const points=Array.from({length:401},(_,i)=>project(-4+i/50).join(',')).join(' ');
    const [px,py]=project(x),[re,im]=coord(x);
    plane.innerHTML='<g stroke="#486585" fill="none"><path d="M30 118 H270 M150 8 V228"/><circle cx="150" cy="118" r="100"/></g>'+
      (spiral?'<polyline points="'+points+'" stroke="#ffca68" fill="none" stroke-width="2"/>':'')+
      '<path d="M150 118 L'+px+' '+py+'" stroke="#78dce8" stroke-width="3"/>'+
      '<circle cx="'+px+'" cy="'+py+'" r="5" fill="#fa94ca"/>'+
      '<text x="150" y="247" fill="#eef3fb" text-anchor="middle" font-size="13">(Re | Im) = ('+fmt(re)+' | '+fmt(im)+')</text>';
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
