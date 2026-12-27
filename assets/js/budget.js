/* V27: first slider is horizontal coordinate, all others vary the family. */
(() => {
 const $=id=>document.getElementById(id), controls=Array.from(document.querySelectorAll('#visualization input'));
 const fmt=x=>Number(x.toPrecision(6)).toLocaleString('de-DE',{maximumSignificantDigits:6});
 const ink=['#78dce8','#ffcc66','#eb95c2'];
 const labels=JSON.parse($('chart').dataset.labels);
 const svg=(tag,attrs,content='')=>{
   const n=document.createElementNS('http://www.w3.org/2000/svg',tag);
   Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,v)); n.textContent=content; $('chart').append(n);
 };
const phi=(1+Math.sqrt(5))/2;
function fib(n){let a=0,b=1;for(let i=0;i<n;i++) [a,b]=[b,a+b];return a}
function gcd(a,b){return b===0?a:gcd(b,a%b)}
const scale=(a,b)=>(a+b)/gcd(a+b,2);
const left=(a,b)=>2*scale(a,b)**2*a*b;
const right=(a,b)=>2*a*b/gcd(a+b,2)*scale(a,b)*(a+b);
function divs(n){
 const values=[];
 for(let d=1;d*d<=n;d++) if(n%d===0){
   values.push(d);
   if(d*d!==n)values.push(n/d);
 }
 return values;
}
const first=m=>divs(m*m).filter(d=>d%2===m%2);
const valid=m=>first(m).filter(d=>(m*m/d)%2===m%2);
function solutions(m){
 const values=[],bound=m*m+m;
 for(let a=1;a<=bound;a++){
  if(2*a<=m)continue;
  const b=m*a/(2*a-m);
  if(Number.isInteger(b)&&b>0&&b<=bound)values.push(a);
 }
 return values;
}
const countSol=m=>solutions(m).length,maxA=m=>Math.max(...solutions(m));
function tauSq(n){
 let count=1;
 for(let p=2;p<=n;p++){
  let e=0;
  while(n%p===0){n/=p;e++}
  count*=2*e+1;
 }
 return count;
}
function evenCount(n){
 let s=0;
 while(n%2===0){s++;n/=2}
 return (2*s-1)*tauSq(n);
}
 const compute=({
  PosRat: (x,b)=>[x/b,b/x,(x/b)*(b/x)],
  betaOfRatio: (x,b)=>[(x-b)/(x+b),2*b/(x+b),2*x/(x+b)],
  posRat_dense: (x)=>[Math.floor(x*Math.SQRT2)/x,Math.SQRT2,Math.ceil(x*Math.SQRT2)/x],
  fixed_diophantine_not_closed: (x)=>[3*x,10,3*x-10],
  goldenRatio_pow_eq_fib: (x)=>[fib(x+1)*phi,fib(x),phi**(x+1)],
  goldenRatio_pow_nat_irrational: (x)=>[fib(x),fib(x-1),(phi**x-fib(x-1))/fib(x)],
  goldenRatio_zpow_even_irrational: (x)=>[phi**(2*x),phi**(-2*x),phi**(2*x)*phi**(-2*x)],
  coprime_add_mul: (x)=>[gcd(x,5),gcd(x+5,5*x),1],
  gcd_add_two_mul: (x)=>[gcd(x,5),gcd(x+5,10*x),gcd(x+5,2)],
  kMin: (x,b)=>[x+b,gcd(x+b,2),(x+b)/gcd(x+b,2)],
  mMin: (x,b)=>[2*x*b,gcd(x+b,2),2*x*b/gcd(x+b,2)],
  nMin: (x,b)=>[x*(x+b)/gcd(x+b,2),b*(x+b)/gcd(x+b,2),(x+b)**2/gcd(x+b,2)],
  gcd_two_dvd_two_mul: (x,b)=>[gcd(x+b,2),2*x*b/gcd(x+b,2),2*x*b%gcd(x+b,2)],
  gcd_two_pos: (x)=>[x,gcd(x,2),1],
  canonical_diophantine_holds: (x,b)=>[left(x,b),right(x,b),left(x,b)-right(x,b)],
  diophantine_scale_iff_dvd_kMin: (x)=>[x%5,12*x%5,Number(x%5===0)],
  posRat_eq_one_of_isOfFinOrder: (x)=>[1.5**x,(2/3)**x,1],
  posRat_finite_subgroup_trivial: (x)=>[x+1,1,x],
  diophantine_iff_factorized: (x)=>[24*x-6*(x+12),(2*x-6)*18-36,2*(24*x-6*(x+12))],
  diophantine_factors_pos: (x)=>[2*x,18*x,0],
  diophantineSolutions: (x)=>[x*x+x,countSol(x),1],
  mem_diophantineSolutions_iff: (x)=>[x*x+x,(x*x+x)/2,maxA(x)],
  divisorOfSol: (x)=>[2*x,2*x-6,Math.max(0,2*x-6)],
  exactDivisors: (x)=>[divs(x*x).length,first(x).length,valid(x).length],
  card_diophantine_eq_card_exactDivisors: (x)=>[countSol(x),valid(x).length,countSol(x)-valid(x).length],
  exactDivisors_odd: (x)=>[divs((2*x+1)**2).length,valid(2*x+1).length,divs((2*x+1)**2).length-valid(2*x+1).length],
  card_diophantine_odd: (x)=>[2*x+1,countSol(2*x+1),tauSq(2*x+1)],
  card_exactDivisors_two_pow_mul_odd: (x)=>[2*x-1,divs((3*2**x)**2).length,valid(3*2**x).length],
  card_diophantine_even: (x)=>[countSol(2*x),tauSq(2*x),evenCount(2*x)],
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
