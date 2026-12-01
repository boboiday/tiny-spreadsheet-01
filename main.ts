import{mkdirSync as K,readdirSync as D,readFileSync as R,writeFileSync as W}from'node:fs';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
const E=c=>({e:c}),isE=v=>typeof v=='object'&&v&&'e'in v,fl=Math.floor;
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d?\d?(?::\$?[A-Z]\$?[1-9]\d?\d?)?)(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
let RF;
function days(y,m,d){y-=m<=2?1:0;const a=fl(y/400),o=y-a*400;return a*146097+o*365+(o/4|0)-(o/100|0)+((153*(m>2?m-3:m+9)+2)/5|0)+d-1-719468;}
function civil(z){z+=719468;const a=z/146097|0;z%=146097;const o=(z-(z/1460|0)+(z/36524|0)-(z/146096|0))/365|0,d=z-(365*o+(o/4|0)-(o/100|0)),p=(5*d+2)/153|0,m=p+(p<10?3:-9);return[o+a*400+(m<=2?1:0),m,d-((153*p+2)/5|0)+1];}
function parse(src){
RF=[];const ts=[];let m;TOK.lastIndex=0;while(m=TOK.exec(src))ts.push(m);
let i=0;
const op=v=>ts[i]?.[5]===v;
const P={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
const ex=p=>{let a=pc();for(;;){const q=P[ts[i]?.[5]];if(!(q>=p))break;const o=ts[i++][5];a=['b',o,a,ex(q+1)];}return a;};
const prim=()=>{const t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const[a,b]=t[3].replaceAll('$','').split(':').map(at);const q=b?[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]:[a[0],a[1]];RF.push(q);return[(b?'g':'r'),...q];}
if(t[4]){const w=t[4].toUpperCase();if(op('(')){i++;const a=[];while(!op(')')){a.push(ex(1));if(op(','))i++;}i++;return['f',w,a];}return w==='TRUE'?['l',true]:w==='FALSE'?['l',false]:['n',w];}
const e=ex(1);i++;return e;};
const un=()=>op('-')||op('+')?['u',ts[i++][5],un()]:prim();
const pc=()=>{let a=un();while(op('%')){i++;a=['p',a];}return a;};
return ex(1);}
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
function toN(v){if(typeof v!='string')return typeof v=='number'?v:v===null?0:isE(v)?v:v?1:0;const m=NT.exec(v);return m?+m[1]/(m[2]?100:1):E('#VALUE!');}
function toT(v){return typeof v=='string'?v:v===null?'':isE(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':String(+v.toPrecision(15));}
function toB(v){let u;if(typeof v=='boolean')return v;if(isE(v))return v;if(v===null)return false;if(typeof v=='number')return v!==0;return(u=v.toUpperCase())=='TRUE'?true:u=='FALSE'?false:E('#VALUE!');}
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const bl=(v,w)=>v===null?(typeof w=='number'?0:typeof w=='string'?'':false):v;
function ord(a,b){a=bl(a,b);b=bl(b,a);const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x===1){a=a.toLowerCase();b=b.toLowerCase();}return a<b?-1:a>b?1:0;}
function look(v,l,t){let f=-1,k=0;for(const x of l){if(x!==null&&!isE(x)&&rk(x)===rk(v)){const o=ord(x,v);if(t===0){if(o===0)return k;}else if(t===1?o<=0:o>=0)f=k;else break;}k++;}return f;}
const fin=x=>Number.isFinite(x)?x:E('#NUM!');
function wb(text){
const M=new Map(),fr=[];
for(const line of text.split('\n')){if(!line)continue;const[ref,s]=line.split('\t'),[c,r]=at(ref),x={c,r,ref};
if(s[0]==='='){x.f=1;x.ast=parse(s.slice(1));x.rf=RF;fr.push(x);}else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
M.set(r*32+c,x);}
const Fs=[...M.values()].filter(x=>x.f);
for(const f of Fs){const s=new Set();for(const n of f.rf)if(n.length<3){const x=M.get(n[1]*32+n[0]);if(x&&x.f)s.add(x);}else for(const g of Fs)if(g.c>=n[0]&&g.c<=n[2]&&g.r>=n[1]&&g.r<=n[3])s.add(g);f.q=s;}
for(const f of Fs){const s=new Set(f.q);for(const x of s)for(const d of x.q)s.add(d);if(s.has(f))f.cc=1;}
const get=(c,r)=>{const x=M.get(r*32+c);if(!x)return null;if(x.cc)return E('#CIRC!');if(x.f)x.v??=ev(x.ast)??0;return x.v;};
const rc=n=>n[0]=='g'?n.slice(1):n[0]=='r'?[n[1],n[2],n[1],n[2]]:null;
const all=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o;};
const nums=a=>{const o=[];for(const n of a){const q=rc(n);for(const v of q?all(q):[toN(ev(n))]){if(isE(v))return v;if(typeof v=='number')o.push(v);}}return o;};
const cnt=(a,lo,hi)=>a.length>=lo&&a.length<=hi;
const W=a=>{const v=toN(ev(a));return isE(v)?v:Math.trunc(v);};
const gs=(a,f)=>{const x=nums(a);return isE(x)?x:f(x);};
const sm=x=>x.reduce((p,y)=>p+y,0);
const side=(a,l)=>{if(!cnt(a,1,2))return E('#VALUE!');const t=toT(ev(a[0]));if(isE(t))return t;const n=a.length===2?W(a[1]):1;if(isE(n))return n;return n<0?E('#VALUE!'):l?t.slice(0,n):n===0?'':t.slice(-n);};
const part=(a,k)=>{if(!cnt(a,1,1))return E('#VALUE!');let n=toN(ev(a[0]));if(isE(n))return n;n=fl(n);return n<61||n>2958465?E('#NUM!'):civil(n-25569)[k];};
const F={
SUM:a=>gs(a,x=>fin(sm(x))),
AVERAGE:a=>gs(a,x=>x.length?fin(sm(x)/x.length):E('#DIV/0!')),
MIN:a=>gs(a,x=>x.length?Math.min(...x):0),
MAX:a=>gs(a,x=>x.length?Math.max(...x):0),
COUNT:a=>{let n=0;for(const x of a){const q=rc(x);if(q){for(const v of all(q))if(typeof v=='number')n++;continue;}const v=ev(x);n+=typeof v=='number'?1:typeof v=='boolean'||typeof v=='string'&&NT.test(v)?1:0;}return n;},
IF:a=>{if(!cnt(a,2,3))return E('#VALUE!');const c=toB(ev(a[0]));return isE(c)?c:c?ev(a[1]):a.length===3?ev(a[2]):false;},
VLOOKUP:a=>{if(!cnt(a,3,4))return E('#VALUE!');const v=ev(a[0]);if(isE(v))return v;if(v===null)return E('#N/A');const q=rc(a[1]);if(!q)return E('#VALUE!');const c=W(a[2]);if(isE(c))return c;const ap=a.length===4?toB(ev(a[3])):true;if(isE(ap))return ap;if(c<1)return E('#VALUE!');if(c>q[2]-q[0]+1)return E('#REF!');const k=look(v,all([q[0],q[1],q[0],q[3]]),ap?1:0);if(k<0)return E('#N/A');return get(q[0]+c-1,q[1]+k);},
INDEX:a=>{if(!cnt(a,2,3))return E('#VALUE!');const q=rc(a[0]);if(!q)return E('#VALUE!');let row=W(a[1]);if(isE(row))return row;let col=1;if(a.length===3){col=W(a[2]);if(isE(col))return col;}else if(q[1]==q[3]&&q[2]>q[0]){col=row;row=1;}if(row<1||col<1)return E('#VALUE!');if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return E('#REF!');return get(q[0]+col-1,q[1]+row-1);},
MATCH:a=>{if(!cnt(a,2,3))return E('#VALUE!');const v=ev(a[0]);if(isE(v))return v;if(v===null)return E('#N/A');const q=rc(a[1]);if(!q)return E('#VALUE!');let t=1;if(a.length===3){t=W(a[2]);if(isE(t))return t;t=Math.sign(t);}if(q[1]!==q[3]&&q[0]!==q[2])return E('#N/A');const k=look(v,all(q),t);return k<0?E('#N/A'):k+1;},
CONCAT:a=>{let s='';for(const x of a){const q=rc(x);for(const v of q?all(q):[ev(x)]){const t=toT(v);if(isE(t))return t;s+=t;}}return s;},
LEFT:a=>side(a,1),RIGHT:a=>side(a,0),
LEN:a=>{if(!cnt(a,1,1))return E('#VALUE!');const t=toT(ev(a[0]));return isE(t)?t:t.length;},
DATE:a=>{if(!cnt(a,3,3))return E('#VALUE!');const p=a.map(W);for(const n of p)if(isE(n))return n;const[y,m,d]=p;if(y<1900||y>9999)return E('#NUM!');const mo=y*12+m-1,yy=fl(mo/12),s=days(yy,mo-yy*12+1,1)+d+25568;return s<61||s>2958465?E('#NUM!'):s;},
YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2),};
function bn(op,a,b){
if(op=='&'){const s=toT(a),t=toT(b);return isE(s)?s:isE(t)?t:s+t;}
if(op[1]||'=<>'.includes(op)){if(isE(a))return a;if(isE(b))return b;const o=ord(a,b);return{'=':o===0,'<>':o!==0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0}[op];}
const x=toN(a);if(isE(x))return x;const y=toN(b);if(isE(y))return y;
if(op==='/')return y===0?E('#DIV/0!'):fin(x/y);
if(op==='^'){if(x===0&&y===0)return E('#NUM!');if(x===0&&y<0)return E('#DIV/0!');const p=Math.pow(x,y);return p!==p?E('#NUM!'):fin(p);}
return fin({'+':x+y,'-':x-y,'*':x*y}[op]);}
function ev(n){switch(n[0]){
case'l':return n[1];
case'r':return get(n[1],n[2]);
case'g':return E('#VALUE!');
case'n':return E('#NAME?');
case'u':{const v=ev(n[2]),x=toN(v);return n[1]==='+'?v:isE(x)?x:-x||0;}
case'p':{const x=toN(ev(n[1]));return isE(x)?x:x/100;}
case'f':return typeof F[n[1]]=='function'?F[n[1]](n[2]):E('#NAME?');
case'b':return bn(n[1],ev(n[2]),ev(n[3]));}}
const fmt=v=>isE(v)?v.e:typeof v=='string'?JSON.stringify(v):typeof v=='boolean'?(v?'TRUE':'FALSE'):String(v||0);
return fr.map(x=>x.ref+'\t'+fmt(get(x.c,x.r))+'\n').join('');}
for(const id of D(I)){const d=O+'/'+id;K(d,{recursive:!0});W(d+'/values.txt',wb(R(I+'/'+id+'/workbook.txt','utf8')));}
