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
  "det_gram_snoc_le": (x)=>[1+x*x-x*x,1+x*x,x*x],
  "det_gram_le_sub_mul_norm_sq": (x)=>[(1+x*x)**2-x*x-x*x*(1+x*x),(1+x*x)**2,x**4+2*x*x],
  "log_det_gram_upper_bound": (x)=>[Math.log(1),2*Math.log(1+x*x),Math.log((1+x*x)**2)],
  "covolume_add_index_nonneg": (x)=>[Math.log(4)+2*x*Math.log(2),-Math.log(4),2*x*Math.log(2)],
  "volume_height_le_iff_valuation_sum_ge": (x)=>[-x*Math.log(2),0,x*Math.log(2)],
  "lower_bound_from_volume_height": (x)=>[2*(x-3),4,10-2*x],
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
 const get=id=>document.getElementById(id);
 if(!get('tests')) return;
 function update(){
   const c=Number(get('cost').value),v=Number(get('volume').value);
   const tests=[['Kovolumen',0,c+1+v],['Volumenschranke',v,-2],['Folgerung',1,c]];
   get('tests').replaceChildren(...tests.map(([label,left,right])=>{
     const li=document.createElement('li');
     li.textContent=label+' · '+left+' ≤ '+right+(left<=right?' ✓ erfüllt':' ✗ verletzt');
     return li;
   }));
   get('verdict').textContent=c+1+v<0?'Die Kovolumenbedingung fehlt. Der Satz ist hier nicht anwendbar.':
     v<=-2?'Alle Voraussetzungen gelten. Die Folgerung ist gesichert.':
     c<1?'Ohne die Volumenschranke reichen die übrigen Voraussetzungen nicht aus. Die Folgerung ist falsch.':
     'Die Folgerung trifft hier zu, obwohl die Volumenschranke fehlt. Der Satz ist nicht anwendbar.';
 }
 get('cost').onchange=get('volume').onchange=update;
 function set(c,v){get('cost').value=c; get('volume').value=v; update()}
 get('omit').onclick=()=>set(0,-1);
 get('tight').onclick=()=>set(1,-2);
 update();
})();
