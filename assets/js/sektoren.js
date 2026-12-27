(()=>{
'use strict';
const by=id=>document.getElementById(id);
const entries=by('entries'), slider=by('ell');
if(slider){
 const lg=n=>{let s=0;for(let i=2;i<=n;i++)s+=Math.log(i);return s};
 function draw(){
  const L=+slider.value,N=Math.floor(L/2),n=+by('order').value;
  const abs=j=>lg(2*j+1)-(j+1)*Math.log(L);
  const sig=j=>lg(j)-j*Math.log(.8)-(j+1)*Math.log(L);
  const x=j=>54+615*j/N,y=v=>135-100*v/L;
  const path=f=>Array.from({length:N+1},(_,i)=>(i?'L':'M')+x(i)+' '+y(f(i))).join(' ');
  by('curves').innerHTML='<defs><clipPath id="windowB"><rect x="54" y="12" width="616" height="230"/></clipPath></defs>'+
    [1,0,-.5,-1].map(t=>'<path d="M54 '+y(t*L)+'h616" stroke="currentColor" opacity=".22"/><text x="1" y="'+(5+y(t*L))+'" fill="currentColor">'+t+'</text>').join('')+
    '<g clip-path="url(#windowB)" fill="none" stroke-width="3"><path stroke="#de9236" d="'+path(abs)+'"/><path stroke="#259ba3" d="'+path(sig)+'"/><path stroke="currentColor" stroke-width="1.5" d="M'+x(n)+' 10V245"/></g><text x="54" y="265" fill="currentColor">0</text><text x="555" y="265" fill="currentColor">n ≤ '+N+'</text>';
  by('stats').textContent='ℓ = '+L+' · n = '+n+' · absolut '+(abs(n)/L).toFixed(3)+' · signiert '+(sig(n)/L).toFixed(3);
 }
 slider.oninput=()=>{by('order').max=Math.floor(+slider.value/2);draw()};
 by('order').oninput=draw;slider.oninput();
 const nodes=Array.from(entries.children);
 function filter(){
   const q=by('find').value.toLowerCase(),v=by('group').value;
   const hit=nodes.filter(a=>(!v||a.dataset.group===v)&&a.textContent.toLowerCase().includes(q));
   entries.replaceChildren(...hit);by('count').textContent=hit.length+' Treffer';
 }
 by('find').oninput=filter;by('group').onchange=filter;filter();
}
const line=by('line');
if(line){
 const rows=by('src').textContent.trimEnd().split('\n'), n=rows.length;
 line.max=n;
 function show(){
  const k=+line.value;
  by('step').textContent='Zeile '+k+' / '+n;
  by('fragment').textContent=rows.slice(Math.max(0,k-4),k-1).join('\n')+(k>1?'\n':'');
  by('now').textContent=rows[k-1];
  by('prev').disabled=k===1;by('next').disabled=k===n;
  const w=Math.min(9,570/n);
  by('trace').innerHTML=rows.map((r,i)=>{
   const h=Math.min(105,4+r.trim().length);
   return '<rect x="'+(10+i*580/n)+'" y="'+(114-h)+'" width="'+w+'" height="'+h+'" fill="'+(i===k-1?'#de9236':i<k?'#259ba3':'currentColor')+'" opacity="'+(i<k?1:.25)+'"/>';
  }).join('');
 }
 line.oninput=show;by('prev').onclick=()=>{line.stepDown();show()};by('next').onclick=()=>{line.stepUp();show()};show();
}
})();
(()=>{
 const el=document.getElementById('scaleX');
 if(!el)return;
 function draw(){
  const X=Number(el.value),y=Math.sqrt(1.25*X),a=Math.log(1.25)/4;
  const terms=[];let S=0,L=0;
  for(let n=X;n<=1.25*X;n++){
   let mu=1,m=n,p=1;
   for(let d=2;d*d<=m;d++){
    if(m%d)continue;
    p=d;m/=d;mu*=-1;
    while(m%d===0){m/=d;mu=0}
   }
   if(m>1){p=m;mu*=-1}
   const t=Math.log(n/X),w=[1,-4,6,-4,1].reduce((z,c,j)=>z+c*Math.max(0,t-j*a)**2/2,0);
   const v=n===X||4*n===5*X?0:mu*w/n;
   if(p<=y)S+=v;else L+=v;
   terms.push({v,n,p});
  }
  const k=85/Math.max(1e-18,...terms.map(t=>Math.abs(t.v))),dx=620/terms.length;
  document.getElementById('terms').innerHTML='<path d="M10 95H630" stroke="currentColor"/>'+terms.map(({v,n,p},i)=>'<rect x="'+(10+i*dx)+'" y="'+(95-Math.max(0,v*k))+'" width="'+.82*dx+'" height="'+Math.abs(v*k)+'" fill="'+(p<=y?'#259ba3':'#de9236')+'"><title>n = '+n+' · P = '+p+' · '+v.toPrecision(4)+'</title></rect>').join('');
  document.getElementById('sums').textContent='X = '+X+' · y = '+y.toFixed(2)+' · S = '+S.toPrecision(5)+' · L = '+L.toPrecision(5)+' · T = '+(S+L).toPrecision(5);
 }
 el.oninput=draw;draw();
})();
(()=>{
 const el=document.getElementById('prime');
 if(!el)return;
 const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
 primes.forEach(p=>el.add(new Option(p,p)));el.value='7';
 function smooth(B,y){
  let total=0;
  for(let n=1;n<=B;n++){
   let k=n,sign=1;
   for(const p of primes){
    if(p>y)break;
    if(k%p===0){k/=p;sign*=-1;if(k%p===0){sign=0;break}}
   }
   if(k===1)total+=sign*n;
  }
  return total;
 }
 function show(){
  const p=+el.value,before=smooth(240,p-1),after=smooth(240,p),lower=smooth(Math.floor(240/p),p-1);
  const a=[before,-p*lower,after],k=185/Math.max(1,...a.map(Math.abs));
  document.getElementById('jumpbars').innerHTML='<path d="M360 0V160" stroke="currentColor"/>'+a.map((v,i)=>'<text fill="currentColor" x="5" y="'+(33+50*i)+'">'+['Vorher','Sprung','Nachher'][i]+'</text><rect x="'+(360+Math.min(0,k*v))+'" y="'+(10+i*50)+'" height="32" width="'+Math.abs(v*k)+'" fill="'+(v<0?'#de9236':'#259ba3')+'"/><text x="560" y="'+(33+i*50)+'" fill="currentColor">'+v+'</text>').join('');
  document.getElementById('jumps').textContent='Nachher − vorher = '+(after-before)+' · Gegenrechnung −'+p+' × ('+lower+') = '+(-p*lower)+' · B′ = '+Math.floor(240/p);
 }
 el.onchange=show;show();
})();
