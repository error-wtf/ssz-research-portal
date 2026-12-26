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
 const R=x=>(1+x)/(1-x), B=x=>(x-1)/(x+1), E=x=>1/(1-x*x), O=x=>x*E(x);
 const H=Math.atanh,I=x=>x===0?1:H(x)/x;
 const sum=(x,n,weight)=>Array.from({length:n},(_,k)=>x**(2*k)/weight(k)).reduce((a,b)=>a+b,0);
 const S=(x,n)=>sum(x,n,k=>2*k+1), G=(x,n)=>sum(x,n,()=>1);
 const compute=({
  chartRatio: (x)=>[1+x,1-x,R(x)],
  chartInverse: (x)=>[x-1,x+1,B(x)],
  chartEven: (x)=>[1-x*x,E(x),.5/(1-x)+.5/(1+x)],
  chartOdd: (x)=>[x,O(x),.5/(1-x)-.5/(1+x)],
  chartPlus: (x,m)=>[x,m,(x+m)/2],
  chartMinus: (x,m)=>[x-m,(x-m)/2,(m-x)/2],
  chart_ratio_positive: (x)=>[1+x,1-x,R(x)],
  chart_inverse_sublight: (x)=>[B(x),1+B(x),1-B(x)],
  chart_inverse_ratio: (x)=>[x,R(x),B(R(x))],
  chart_ratio_inverse: (x)=>[x,B(x),R(B(x))],
  chart_ratio_reverse: (x)=>[R(x),R(-x),R(x)*R(-x)],
  chart_even_reverse: (x)=>[E(x),E(-x),E(-x)-E(x)],
  chart_odd_reverse: (x)=>[O(x),O(-x),O(x)+O(-x)],
  chart_reconstruct_beta: (x)=>[O(x),E(x),O(x)/E(x)],
  chart_norm_hyperbola: (x)=>[(E(x)-.5)**2,O(x)**2,(E(x)-.5)**2-O(x)**2],
  chart_directed_plus: (x)=>[E(x),O(x),E(x)+O(x)],
  chart_directed_minus: (x)=>[E(x),-O(x),E(x)-O(x)],
  chart_pair_product: (x,m)=>[((x+m)/2)**2,((x-m)/2)**2,x*m],
  chart_pair_inverse: (x,m)=>[(x+m)/2,(x+m)/2+(x-m)/2,(x+m)/2-(x-m)/2],
  chart_ratio_composition: (x,b)=>[R(x),R(b),R(x)*R(b)],
  chart_measured_inverse: (x,m)=>[B(x/m),(x-m)/(x+m),(3*x-3*m)/(3*x+3*m)],
  chart_reconstruct_common_scale: (x,m)=>[2*x*m/(x+m),2*x*m/(x+m)/(1-(x-m)/(x+m)),2*x*m/(x+m)/(1+(x-m)/(x+m))],
  chartSeries: (x,n)=>[S(x,n),n?x**(2*n-2)/(2*n-1):0,S(x,n+1)],
  chartGeom: (x,n)=>[G(x,n),x*x*G(x,n),G(x,n+1)],
  chart_series_zero: (x)=>[S(0,x),x,S(0,x+1)],
  chart_series_reverse: (x,n)=>[S(x,n),S(-x,n),S(x,n)-S(-x,n)],
  chart_geom_finite_remainder: (x,n)=>[(1-x*x)*G(x,n),x**(2*n),(1-x*x)*G(x,n)+x**(2*n)],
  chart_coeff_inverse: (x,A)=>[2*x+1,A/(2*x+1),(2*x+1)*(A/(2*x+1))],
  chart_coeff_roundtrip: (x,A)=>[A,(2*x+1)*A,(2*x+1)*A/(2*x+1)],
  chartMinkowski: (x,w,v,z)=>[x*v,w*z,x*v-w*z],
  chart_pair_invariant: (x,u,w,v,z)=>[u*v-w*z,(u+x*w)*(v+x*z)-(x*u+w)*(x*v+z),((u+x*w)*(v+x*z)-(x*u+w)*(x*v+z))/(1-x*x)],
  chart_even_noninjective: (x)=>[x,-x,E(x)],
  chartEta: (x)=>[Math.log1p(x),Math.log1p(-x),H(x)],
  chartIsotropic: (x)=>[H(x),I(x),I(x)-1],
  chart_eta_zero: (x)=>[H(x),H(0),x],
  chart_eta_reverse: (x)=>[H(x),H(-x),H(x)+H(-x)],
  chart_isotropic_zero: (x)=>[I(x),x===0?0:H(x)/x,x===0?1:0],
  chart_beta_isotropic: (x)=>[I(x),x*I(x),H(x)],
  chart_isotropic_reverse: (x)=>[I(x),I(-x),H(-x)],
  chart_eta_exp_ratio: (x)=>[Math.exp(H(x)),Math.exp(2*H(x)),R(x)],
  chart_eta_derivative: (x)=>[E(x),(H(x+.0001)-H(x-.0001))/.0002,H(x)],
  chart_beta_isotropic_derivative: (x)=>[x*I(x),((x+.001)*I(x+.001)-(x-.001)*I(x-.001))/.002,E(x)],
  chart_isotropic_noninjective: (x)=>[I(x),I(-x),2*x],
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
