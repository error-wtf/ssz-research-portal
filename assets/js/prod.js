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
  log_nat_eq_sum_padicValNat: (x)=>[x*Math.log(2),Math.log(3),Math.log(3*2**x)],
  padicValRat_eq_num_sub_den: (x)=>[Math.max(x,0),Math.max(-x,0),x],
  log_abs_rat_eq_sum_padicValRat: (x)=>[x*Math.log(2),-Math.log(3),Math.log(2**x/3)],
  primeFinset: (x)=>[x,[2,3,5,7,11,13].filter(p=>p<=x).length,x-[2,3,5,7,11,13].filter(p=>p<=x).length],
  mem_primeFinset: (x)=>[5,Number(5<=x),Number([2,3,5,7,11,13].filter(p=>p<=x).includes(5))],
  finite_support_padicValRat: (x)=>[x,-1,1+Number(x!==0)],
  log_abs_rat_eq_finsum_padicValRat: (x)=>[x*Math.log(3),Math.log(5),Math.log(5*3**x)],
  rational_product_formula_finset: (x)=>[Math.log(2**x/3),Math.log(3)-x*Math.log(2),Math.log(2**x/3)+(Math.log(3)-x*Math.log(2))],
  rational_product_formula_finsum: (x)=>[Math.log(5*3**x),-Math.log(5)-x*Math.log(3),Math.log(5*3**x)+(-Math.log(5)-x*Math.log(3))],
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
 const byId=id=>document.getElementById(id);
 if(!byId('terms')) return;
 const fmt=v=>v.toLocaleString('de-DE',{maximumFractionDigits:7});
 function calculate(){
   let a=Number(byId('num').value),b=Number(byId('den').value);
   const ordinary=Math.log(a/b), contributions=[];
   byId('terms').replaceChildren();
   function update(){
     const sum=contributions.reduce((s,t)=>s+(t.skip?0:t.value),0);
     const residual=Math.abs(ordinary+sum)<1e-12?0:ordinary+sum;
     byId('balance').textContent='ln |q| = '+fmt(ordinary)+' · Summe der gewählten Beiträge = '+fmt(sum)+' · Rest = '+fmt(residual);
   }
   for(let p=2;p<=Math.max(a,b);p++){
     let v=0;
     while(a%p===0){a/=p;v++}
     while(b%p===0){b/=p;v--}
     if(!v) continue;
     const term={value:-v*Math.log(p),skip:false};
     contributions.push(term);
     const row=byId('terms').insertRow(),button=document.createElement('button');
     button.textContent=p;
     button.setAttribute('aria-label','Primstelle '+p+' einbeziehen');
     button.setAttribute('aria-pressed','true');
     row.insertCell().append(button);
     row.insertCell().textContent=v;
     const value=row.insertCell();
     value.textContent=fmt(term.value);
     button.onclick=()=>{
       term.skip=!term.skip;
       button.setAttribute('aria-pressed',String(!term.skip));
       value.style.textDecoration=term.skip?'line-through':'none';
       update();
     };
   }
   update();
 }
 byId('num').onchange=byId('den').onchange=calculate;
 calculate();
})();
