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
  "scaledLift": (x)=>[2**(-x),1,0],
  "scaledClearer": (x)=>[2**x,1,0],
  "volumeZ_id": (x)=>[x,1**x,1**(2*x)],
  "volumeZ_smul_id": (x)=>[x,x*x,x**4],
  "volumeZ_scaledLift_at": (x)=>[2**(-x),2**(-2*x),2**(-4*x)],
  "volumeZ_ratio_scaledLift": (x)=>[2**(-4*x),2**(4*x),1],
  "padicValRat_ratio_scaledLift": (x)=>[x,4*x,0],
  "scaled_b_volume_eq": (x)=>[4*x,4*x*Math.log(2),-4*x*Math.log(2)],
  "scaled_minimal_clearer_isPIntegral": (x)=>[2**(-x),2**x,2**(-x)*2**x],
  "scaled_minimal_delta_eq": (x)=>[x,2*x,2*x*Math.log(2)],
  "scaled_cancellation_exact": (x)=>[4*x*Math.log(2),-4*x*Math.log(2),4*x*Math.log(2)-4*x*Math.log(2)],
  "scaled_any_clearer_index_ge": (x)=>[2,2+x,x],
  "scaled_cancellation_lower_bound": (x)=>[2*(2+x)*Math.log(2),-4*Math.log(2),2*x*Math.log(2)],
  "general_scalar_rescaling_invariant": (x)=>[4-4*x,-4*x,(4-4*x)-(-4*x)],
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
 const grid=document.getElementById('matrix-grid');
 if(!grid) return;
 let active;
 for(let a=0;a<=4;a++){
   const row=grid.insertRow(),th=document.createElement('th');
   th.scope='row'; th.textContent=a; row.append(th);
   for(let b=0;b<=4;b++){
     const valid=a>=2 && b>=2;
     const state=valid?'zulässig':a+b>=4?'nur Schranke erfüllt':'Schranke verletzt';
     const btn=document.createElement('button');
     btn.textContent=valid?'✓':a+b>=4?'!':'×';
     btn.style.cssText='width:2.4em;background:'+(valid?'#78dce8':a+b>=4?'#ffcc66':'#eb95c2');
     btn.setAttribute('aria-label','a = '+a+', b = '+b+', '+state);
     btn.setAttribute('aria-pressed','false');
     btn.onclick=()=>{
       if(active){
         active.style.boxShadow='';
         active.setAttribute('aria-pressed','false');
       }
       active=btn;
       btn.style.boxShadow='inset 0 0 0 4px #723b8b';
       btn.setAttribute('aria-pressed','true');
       document.getElementById('selection').textContent=
         'C = diag('+2**a+', '+2**b+') · ν₂(det C) = '+(a+b)+' · Bewertungen nach Skalierung ('+(a-2)+', '+(b-2)+') · '+state;
     };
     row.insertCell().append(btn);
     if(a===0 && b===4) btn.click();
   }
 }
})();
