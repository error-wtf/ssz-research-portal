/* B1: first slider is horizontal coordinate, all others vary the family. */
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
  "blockScale": (x)=>[3,0,x],
  "det_blockScale": (x)=>[3,x,3*x],
  "blockLift": (x)=>[3,x,2*x],
  "blockLift_eq_mul_blockScale": (x)=>[x,1*0+1*x,x-(1*0+1*x)],
  "det_block_gram_eq": (x)=>[4,(3*x)**2,9*(5*x*x)-(3*x)**2],
  "det_gram_reindex_eq": (x)=>[x,x*x*1,1*x*x],
  "isPIntegral_gramMat_entries": (x)=>[1,x/3,1+(x/3)**2],
  "det_gram_fromCols_ratio": (x)=>[x*x*(x*x+4)-x**4,4,x*x],
  "local_gram_valuation_ge": (x)=>[2-2*x,2,2*x],
  "log_det_gram_lower_bound": (x)=>[Math.log(4)-2*x*Math.log(2),Math.log(4),2*x*Math.log(2)],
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
  $('values').replaceChildren(...samples.map((row,i)=>{
    const tr=document.createElement('tr');
    if(a+i===x){
      tr.setAttribute('aria-current','true');
      tr.style.background='#244668';
    }
    const th=document.createElement('th');
    th.scope='row';
    th.textContent=fmt(a+i);
    tr.append(th);
    row.forEach(v=>tr.insertCell().textContent=fmt(v));
    return tr;
  }));
  $('readings').replaceChildren();
  active.forEach((v,j)=>{
    if(discrete) samples.forEach((row,i)=>svg('circle',{cx:X(a+i),cy:Y(row[j]),r:5-j,fill:ink[j]}));
    else svg('polyline',{points:samples.map((r,i)=>(86+480*i/n)+','+Y(r[j])).join(' '),fill:'none',stroke:ink[j],'stroke-width':3,'stroke-dasharray':['none','9 5','3 5'][j]});
    svg('circle',{cx:X(x),cy:Y(v),r:8-2*j,stroke:ink[j],fill:'none','stroke-width':2});
    const p=document.createElement('div'); p.style.color=ink[j];p.textContent=labels[j]+' = '+fmt(v); $('readings').append(p);
  });
 }
 const chart=$('chart');
 chart.style.cursor='pointer';
 chart.onclick=event=>{
   const pt=new DOMPoint(event.clientX,event.clientY).matrixTransform(chart.getScreenCTM().inverse());
   const axis=controls[0];
   axis.value=Math.round(Number(axis.min)+(pt.x-86)*(axis.max-axis.min)/480);
   draw();
 };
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

(() => {
 const el=id=>document.getElementById(id);
 if(!el('area')) return;
 function update(){
   const c=Number(el('left').value), g=Number(el('right').value);
   const u=[2*c,c], v=[-g,g];
   const det=u[0]*v[1]-u[1]*v[0];
   const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
   const gram=dot(u,u)*dot(v,v)-dot(u,v)**2;
   el('area').setAttribute('points',[[0,0],u,[u[0]+v[0],u[1]+v[1]],v].join(' '));
   for(const [id,vec] of [['first',u],['second',v]]){
     el(id).setAttribute('x2',vec[0]);
     el(id).setAttribute('y2',vec[1]);
   }
   el('gram-result').textContent='det B = '+det+' · det(BᵀB) = '+gram+' · 9c²γ² = '+9*c*c*g*g;
 }
 el('left').onchange=el('right').onchange=update;
 update();
})();
