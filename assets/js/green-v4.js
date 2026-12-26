(()=>{
'use strict';
const area=document.querySelector('.g-plot');
if(!area)return;
const sel=document.getElementById('g-select'),q=s=>area.querySelector(s),svg=q('svg'),box=q('[data-controls]'),cert=window.greenCert;
const {cosh,sinh,exp,log,abs,min,max,PI,pow}=Math;
const num=x=>Math.abs(x)<1e-5&&x!==0?x.toExponential(4):x.toLocaleString('de-DE',{maximumSignificantDigits:6});
const blue='var(--blue)',gold='var(--gold)',ink='var(--text)';
const text=(x,y,v,color=ink,anchor='start')=>'<text x="'+x+'" y="'+y+'" fill="'+color+'" text-anchor="'+anchor+'">'+v+'</text>';
const line=(x,y,z,w,c=ink)=>'<path d="M'+x+' '+y+' L'+z+' '+w+'" fill="none" stroke="'+c+'" stroke-width="2"/>';
const dot=(x,y,c=blue,r=5)=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'"/>';
const f=x=>10*x*(1-x)**2,H=(x,u)=>(1+u*f(x))*(27*x-4)+10*(1-x)*(1-3*x)-11*u*f(x)**2;
function graph(fn,l,h,t,axis,other){
 const xs=Array.from({length:301},(_,i)=>l+(h-l)*i/300),ys=xs.map(fn),os=other?xs.map(other):[];
 const low=min(0,...ys,...os),high=max(0,...ys,...os),X=x=>62+(x-l)*450/(h-l),Y=y=>227-(y-low)*181/(high-low||1);
 const curve=(a,c)=>'<polyline points="'+a.map((v,i)=>X(xs[i])+','+Y(v)).join(' ')+'" fill="none" stroke="'+c+'" stroke-width="3"/>';
 const short=x=>x.toPrecision(3);
 return text(62,23,axis)+line(62,46,62,227)+line(62,Y(0),512,Y(0))+text(54,48,short(high),ink,'end')+text(54,231,short(low),ink,'end')+text(62,257,num(l))+text(512,257,num(h),ink,'end')+curve(ys,blue)+(os.length?curve(os,gold):'')+dot(X(t),Y(fn(t)))+line(X(t),Y(fn(t)),X(t),230,blue)
}
const choose=(k)=>{
 box.innerHTML='';
 const controls={};
 function input(id,title,minv,maxv,init,step){
  const label=document.createElement('label'),el=document.createElement('input'),s=document.createElement('span');
  el.type='range';el.min=minv;el.max=maxv;el.step=step;el.value=init;el.id='gv-'+id;label.htmlFor=el.id;label.append(title+' ',s);box.append(label,el);controls[id]=()=>{s.textContent=num(+el.value);return +el.value};el.oninput=draw;
 }
 const profile=['profile','profile_even','profile_pos','profile_smooth','decay','slope_bound'].includes(k);
 if(profile){input('t','t',k==='slope_bound'?0:-3,3,.5,.01);input('d','δ',0,.25,.125,.001)}
 if(['simple_factor','boundary_gap','nonreal_of_perturbation','rouche',...['profile','profile_even','profile_pos','profile_smooth','decay','slope_bound']].includes(k))input('b','Höhe b',.001,.499,.25,.001);
 if(k==='schur_quarter')input('j','Achtel',1,8,3,1);
 if(['schur','schur_positive'].includes(k)){input('x','x',0,1,.26,.001);input('beta','β',.001,.5,.5,.001)}
 if(k==='fourier')input('B','Streifenbreite B',0,2,.5,.01);
 if(k==='arithmetic_margin')input('idx','Intervall',1,100,51,1);
 if(k==='arithmetic')input('n','Grenze H',1,20,8,1);
 if(k==='disk_zero')input('v','Zentrumswert / Randgrenze',0,.99,.3,.01);
 if(k==='flux_balance'){input('E','Energie E',.01,1,.6,.01);input('rev','Richtung · 0 außen, 1 innen',0,1,0,1)}
 if(k==='rouche'||k==='boundary_gap')input('pct','Anteil am δ-Maximum in %',1,100,100,1);
 function draw(){
  const o=Object.fromEntries(Object.entries(controls).map(([id,get])=>[id,get()]));
  const {t,d,b=.25,beta,x,j,E,B,idx,n,v}=o;
  const c=exp(-1/40)/cosh(b/20),r=min(b/2,(.5-b)/2,1/1024),m=1e-44*r*(2*b-r)/12800,delta=1e-51*r*(2*b-r)*(o.pct||100)/100;
  let pic='',out='',caption='';
  if(profile){
   const phi=a=>10*a*a+d*cosh(2*a)-log(1+c*cosh(a)),der=a=>20*a+2*d*sinh(2*a)-c*sinh(a)/(1+c*cosh(a));
   const th=a=>exp(-phi(a)),P=a=>20+4*d*cosh(2*a)-c*(cosh(a)+c)/(1+c*cosh(a))**2;
   const T=a=>2*der(a)-(8*d*sinh(2*a)-c*sinh(a)*(1-c*cosh(a)-2*c*c)/(1+c*cosh(a))**3)/P(a);
   let fn=th,alt=null,title='θ(t)',lo=-3;
   if(k==='profile_smooth'){fn=a=>-der(a)*th(a);title='θ′(t)'}
   if(k==='decay'){fn=phi;alt=a=>10*a*a-log(1+c*cosh(a));title='Φ(t) und Gaußprofil Φ₀(t)'}
   if(k==='profile_pos'){fn=a=>-phi(a);title='log θ(t)'}
   if(k==='slope_bound'){fn=T;alt=a=>27*a;title='T(t) und 27t';lo=0}
   pic=graph(fn,lo,3,t,title,alt);
   if(k==='profile_even')pic=pic+dot(62+(-t+3)*75,227-181*th(-t)/th(0),gold);
   out='θ(t) = '+num(th(t))+'\n'+(k==='profile_even'?'θ(−t) = '+num(th(-t)):k==='slope_bound'?'P = '+num(P(t))+' · T = '+num(T(t))+'\nT − 27t = '+num(T(t)-27*t):title+' = '+num(fn(t)));
   caption='Numerische Illustration · horizontale Achse t.'+(alt?' Gold zeigt die Vergleichsfunktion.':'')+' Die δ-Auswahl prüft die Geometrie, keine Nullstelle.';
  }else if(k==='flux_balance'){
   let dir=o.rev?-1:1;
   pic=text(270,32,'M₋(0) = M₊(0) = −'+num(E),ink,'middle')+line(30,90,505,90)+line(270,65,270,240)+line(30,90,270,90+130*E,blue)+line(270,90+130*E,505,90,gold)+text(130,74,o.rev?'x →':'← t',blue,'middle')+text(400,74,'x →',gold,'middle')+text(130,265,(o.rev?'−':'+')+num(E),blue,'middle')+text(400,265,'+'+num(E),gold,'middle');
   out='Links in Pfeilrichtung '+num(E*dir)+'\nE₋ − E₊ = 0\nE₋ + E₊ = '+num(2*E);caption='Schematischer Flussverlauf zwischen Rand und Ursprung. Die positiven Energien sind nach außen definiert.';
  }else if(k==='schur'||k==='schur_positive'){
   pic=graph(a=>H(a,beta*beta),0,1,x,'H(x, β²)',k==='schur_positive'?a=>H(a,0):null);
   out='H = '+num(H(x,beta*beta))+'\nf = '+num(f(x))+'\nGewichte '+num(1-4*beta*beta)+' und '+num(4*beta*beta);caption='Horizontale Achse x = t/β.'+(k==='schur_positive'?' Gold zeigt den Rand u = 0.':'');
  }else if(k==='schur_quarter'){
   const vals=cert.bernstein[j-1],z=vals.map(a=>{const [n,d=1]=a.split('/');return n/d});
   pic=text(32,32,'Bernstein-Koeffizienten · k = 0 … 6')+z.map((a,i)=>'<rect x="'+(35+70*i)+'" y="'+(225-165*a/max(...z))+'" width="44" height="'+165*a/max(...z)+'" fill="'+(a===min(...z)?gold:blue)+'"/>'+text(57+70*i,253,i,ink,'middle')).join('');
   out='Intervall ['+(j-1)+'/8, '+j+'/8]\nMinimum '+vals[z.indexOf(min(...z))]+'\n'+vals.join(' · ');caption='Exakte Brüche aus dem Zertifikat. Gold markiert das Minimum. Die Höhe ist je Achtel normiert.';
  }else if(k==='simple_factor'){
   pic=graph(a=>1-cosh(a/20)/cosh(b/20),0,.5,b,'1 − cosh(y/20) / cosh(b/20)');
   out='Im α₀ = '+num(b)+'\n|sin(α₀/20)| = '+num(sinh(b/20));caption='Horizontale Achse y bei Re α = 20π.';
  }else if(k==='fourier'){
   const f=a=>4*Math.sqrt(PI/10)*exp((a+3)**2/40);pic=graph(f,0,2,B,'Obere Grenze für K_B');out='K_B ≤ '+num(f(B))+' (gerundet)';caption='Horizontale Achse B. Der Fehler ist höchstens δ mal diese Schranke.';
  }else if(k==='arithmetic_margin'){
   pic=text(25,28,'Re s von 0,5 bis 1 · 100 Boxen')+Array.from({length:100},(_,i)=>'<rect x="'+(25+4.9*i)+'" y="72" width="4.6" height="135" fill="'+(i===idx-1?gold:blue)+'"/>').join('')+text(25,244,'Im s zwischen 20π − 0,001 und 20π + 0,001');
   out='Re s ∈ ['+num(.5+(idx-1)/200)+', '+num(.5+idx/200)+']\nRe Z₂₅₆ ∈ '+cert.real_part_boxes[idx-1]+'\nRe ζ > 2';caption='Das goldene Feld wählt eine komplexe Intervallrechnung. Die angezeigte Ballnotation ist gerundet.';
  }else if(k==='arithmetic'){
   function mu(k){let s=1;for(let p=2;p<=k;p++)if(k%p===0){k/=p;if(k%p===0)return 0;s=-s}return s}
   const coeff=Array.from({length:32},(_,i)=>Array.from({length:n},(_,j)=>(i+1)%(j+1)===0?mu(j+1):0).reduce((a,b)=>a+b));
   pic=text(20,25,'Koeffizienten für k = 1 … 32')+line(20,145,520,145)+coeff.map((a,i)=>dot(28+i*15.5,145-20*a,i<n?gold:blue)).join('');
   out='H = '+n+' · N = 256\n'+coeff.join(' ');caption='Gold zeigt den vollständigen Teilerbereich. Rechts davon können Reste auftreten.';
  }else if(k==='disk_zero'){
   pic=text(45,34,'Normiertes Randminimum und Zentrum')+line(40,217,495,217)+line(40,60,495,60,gold)+dot(260,217-157*v,blue,8)+text(260,250,'Zentrum',ink,'middle');
   out='Zentrum '+num(v)+' < 1\nAbstand '+num(1-v);caption='Der Goldstrich zeigt die untere Randgrenze. Die Zeichnung gibt keine Funktionswerte im Inneren vor.';
  }else{
   pic=text(270,26,'α₀ = 20π + '+num(b)+'i',ink,'middle')+'<circle cx="270" cy="145" r="95" stroke="var(--blue)" fill="none" stroke-width="3"/>'+line(270,145,365,145,gold)+dot(270,145)+text(315,132,'r',gold)+text(270,273,'r = '+num(r),ink,'middle');
   out='δ = '+num(delta)+'\n4δ = '+num(4*delta)+'\nm/4 = '+num(m/4)+'\nIm α ∈ ('+num(b-r)+', '+num(b+r)+')';caption='Vergrößerte Scheibe, kein numerisch bestimmter Nullstellenort. Der Punkt ist die Ausgangsnullstelle für δ = 0.';
  }
  svg.innerHTML=pic;svg.setAttribute('aria-label',caption+' '+out);q('output').textContent=out;q('[data-caption]').textContent=caption;
 }
 draw()
};
function render(){
 let k=area.dataset.key;
 if(sel){k=location.hash.slice(1);if(!Object.hasOwn(window.greenSections,k))k='rouche';sel.value=k;const [title,limit,path]=window.greenSections[k];document.getElementById('g-title').textContent=title;document.getElementById('g-explain').textContent=limit;document.getElementById('g-go').href='proofs/'+path}
 choose(k)
}
if(sel){sel.onchange=()=>{location.hash=sel.value};window.addEventListener('hashchange',render)}
render()
})();
