/* Rota do dia — funciona sozinho no navegador (sem servidor).
   Lê os prints com OCR (Tesseract.js), acha os endereços no NYC GeoSearch,
   desenha o mapa com OpenStreetMap e prepara as mensagens. Dados só no aparelho. */
{
const APP_URL = "https://igorkarvalho-cloud.github.io/rota-do-dia/";
const Z = 15, D = "#1d63ed", P = "#e11d2a";
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const DIAS = ["domingo","segunda","terça","quarta","quinta","sexta","sábado"];
let S = {data:"", jobs:[]}, view = null, files = [], parar = false, mapBlob = null;

/* ---------- datas e textos ---------- */
/* dia padrão da rota: amanhã; de madrugada e de manhã (antes do meio-dia), hoje */
let dataEscolhida=false;
function amanha(){const d=new Date();if(d.getHours()>=12)d.setDate(d.getDate()+1);return d.getFullYear()+"-"+String(d.getMonth()+1).padStart(2,"0")+"-"+String(d.getDate()).padStart(2,"0")}
function dataBR(s){const [y,m,d]=s.split("-").map(Number);const dt=new Date(y,m-1,d);return {dia:DIAS[dt.getDay()],txt:`${String(d).padStart(2,"0")}/${String(m).padStart(2,"0")}/${y}`,arq:`${String(d).padStart(2,"0")}-${String(m).padStart(2,"0")}-${y}`}}
function mins(h){const m=String(h||"").match(/(\d{1,2})(?::(\d{2}))?\s*([AaPp])/);if(!m)return 480;let x=+m[1]%12;if(/p/i.test(m[3]))x+=12;return x*60+(+(m[2]||0))}
function horaCurta(h){const m=String(h||"").match(/(\d{1,2})(?::(\d{2}))?\s*([AaPp])/);if(!m)return h||"";return m[1]+(m[2]&&m[2]!=="00"?":"+m[2]:"")+" "+m[3].toUpperCase()+"M"}
const CX=["S","M","L","XL","Wardrobe","Cx"];
function caixasTxt(c){return Object.entries(c||{}).filter(([,n])=>+n>0).map(([k,n])=>k+":"+n).join(", ")}
function cxTot(c){return Object.values(c||{}).reduce((a,n)=>a+(+n||0),0)}
const CXN={S:"Small",M:"Medium",L:"Large",XL:"XL",Wardrobe:"Wardrobe",Cx:"caixas"};
function cxLista(c){return Object.entries(c||{}).filter(([,n])=>+n>0).sort((a,b)=>"SMLXLWardrobeCx".indexOf(a[0])-"SMLXLWardrobeCx".indexOf(b[0])).map(([k,n])=>[+n,CXN[k]||k])}
function cxLabel(c){return cxLista(c).map(([n,k])=>n+" "+k).join(" + ")}
function qtd(j){const a=[];if(+j.bins>0)a.push(j.bins+(+j.bins===1?" bin":" bins"));const c=cxLabel(j.caixas);if(c)a.push(c);if(j.extra)a.push(j.extra);return a.join(" + ")||"—"}
function foraHora(j){const m=mins(j.hora);return (j.tipo==="D"&&m!==480)||(j.tipo==="P"&&m!==720)}
function nm(j){const f=String(j.nome).split(" ")[0];return S.jobs.filter(o=>String(o.nome).split(" ")[0]===f).length>1?j.nome:f}

/* ---------- mapa: projeção ---------- */
function merc(lat,lon){const n=256*2**Z;return [(lon+180)/360*n,(1-Math.log(Math.tan(lat*Math.PI/180)+1/Math.cos(lat*Math.PI/180))/Math.PI)/2*n]}
function demerc(x,y){const n=256*2**Z;const lon=x/n*360-180;const k=Math.PI*(1-2*y/n);return [Math.atan(Math.sinh(k))*180/Math.PI,lon]}
const temPos=j=>j.lat!=null&&j.lon!=null;

/* ---------- ordem ---------- */
function dist(a,b){return Math.hypot(a.lat-b.lat,(a.lon-b.lon)*0.76)}
function nn(list,from){const r=[],rest=list.slice();let cur=from;while(rest.length){let bi=0;if(cur){let bd=1e9;rest.forEach((j,i)=>{const d=temPos(j)?dist(cur,j):1e8;if(d<bd){bd=d;bi=i}})}else{let ml=1e9;rest.forEach((j,i)=>{if(temPos(j)&&j.lat<ml){ml=j.lat;bi=i}})}const j=rest.splice(bi,1)[0];r.push(j);if(temPos(j))cur=j}return [r,cur]}
function ordenar(){const A=S.jobs.filter(j=>j.tipo==="D"&&mins(j.hora)<720),Bl=S.jobs.filter(j=>!A.includes(j));let [out,cur]=nn(A,null);for(const t of [...new Set(Bl.map(j=>mins(j.hora)))].sort((a,b)=>a-b)){const [r,c]=nn(Bl.filter(j=>mins(j.hora)===t),cur);out=out.concat(r);cur=c}S.jobs=juntos(out)}
/* mesmo prédio: mesmo número, rua e CEP (ignora o apartamento) */
const VD="#0b7a3b";
const TR={saint:"st",west:"w",east:"e",north:"n",south:"s",street:"st",avenue:"ave",av:"ave",road:"rd",place:"pl",boulevard:"blvd",drive:"dr",lane:"ln",court:"ct",square:"sq",parkway:"pkwy",terrace:"ter",first:"1",second:"2",third:"3",fourth:"4",fifth:"5",sixth:"6",seventh:"7",eighth:"8",ninth:"9",tenth:"10",eleventh:"11",twelfth:"12"};
const tk=t=>t.toLowerCase().replace(/[^a-z0-9 -]/g," ").split(/\s+/).filter(Boolean).map(w=>TR[w]||w.replace(/^(\d+)(st|nd|rd|th)$/,"$1"));
function predio(j){if(!j.end)return "";const {rua,zip}=ruaSemApto(j.end);
 const o=tk(j.end.split(",")[0]);let p=null;if(!/^\d/.test(o[0]||""))return "";
 if(o[1]==="central"&&o[2]==="park"&&o[3])p=o.slice(0,4);else if(o[1]==="ave"&&o[2])p=o.slice(0,3);else if(/^[nsew]$/.test(o[1])&&/^\d+$/.test(o[2]||""))p=o.slice(0,3);
 else{const k=o.findIndex((w,i)=>(i>=2&&/^(st|ave|rd|pl|blvd|dr|ln|ct|sq|pkwy|ter|way|slip|plaza)$/.test(w))||(i>=1&&w==="broadway"));if(k>0)p=o.slice(0,k+1+(/^[ns]$/.test(o[k+1]||"")?1:0))}
 p=p||tk(rua);return p.length>1?p.join(" ")+"|"+zip:""}
/* número do apartamento escrito no endereço ("" se não tiver) */
const SUF=/^(st|ave|rd|pl|blvd|dr|ln|ct|sq|pkwy|ter|way|slip|plaza)$/;
function apto(j){if(!j.end)return "";const lim=t=>t.filter(w=>!/^(apt|apartment|unit|suite|ste|no|number|room|rm)$/.test(w));const pt=j.end.split(","),t=tk(pt[0]),n=(predio(j).split("|")[0]||"").split(" ").filter(Boolean).length;
 let q=n?t.slice(n):[];if(q.length&&SUF.test(q[0])&&!SUF.test(t[n-1]))q=q.slice(1);if(q.length&&/^[ew]$/.test(q[0])&&t[n-1]==="sq")q=q.slice(1);q=lim(q);if(q.length)return q.join(" ").toUpperCase();
 for(const p of pt.slice(1)){const m=p.trim();if(/^(#|(apt|apartment|unit|suite|ste|fl|floor|ph|penthouse)\b)/i.test(m)||/^(\d{1,4}[a-z]?|[a-z]\d{1,3}|ph\w{0,3})$/i.test(m)){const v=lim(tk(m));if(v.length)return v.join(" ").toUpperCase()}}return ""}
const faltaApto=j=>!!j.end&&!!predio(j)&&!j.semApto&&!apto(j);
function porApto(end,a){const p=end.split(",");p[0]=p[0].replace(/\s+(apt|apartment|unit|suite|ste|#)\.?\s*$/i,"").trim()+" Apt "+a;return p.join(",")}
function salvarApto(i,v){const j=S.jobs[i];v=v.replace(/^\s*(apt|apartment|unit|#)\.?\s*/i,"").replace(/[,\n]/g," ").trim().toUpperCase();if(!v||!faltaApto(j))return;j.end=porApto(j.end,v);salvar();status(`${j.nome}: apartamento ${v} salvo.`);tudo()}
const campoApto=(j,i)=>faltaApto(j)?`<div class="ap"><span>Nº do apartamento</span><div><input type="text" data-ap="${i}" placeholder="ex. 5B" autocapitalize="characters" autocomplete="off" aria-label="Número do apartamento de ${esc(j.nome)}"><button type="button" data-aps="${i}">Salvar</button><button type="button" data-apn="${i}">Não tem</button></div></div>`:"";
document.addEventListener("click",e=>{const a=e.target.closest("[data-aps]"),n=e.target.closest("[data-apn]");if(a)salvarApto(+a.dataset.aps,a.parentElement.querySelector("input").value);if(n){const j=S.jobs[+n.dataset.apn];j.semApto=true;salvar();status(`${j.nome}: marcado como endereço sem apartamento.`);tudo()}});
document.addEventListener("keydown",e=>{if(e.key==="Enter"&&e.target.dataset&&e.target.dataset.ap!==undefined)salvarApto(+e.target.dataset.ap,e.target.value)});
function mesmoPredio(a,b){const p=predio(a),q=predio(b);if(!p||!q)return false;if(p===q)return true;const [r1,z1]=p.split("|"),[r2,z2]=q.split("|");
 if(r1===r2&&(!z1||!z2))return true;
 return r1.split(" ")[0]===r2.split(" ")[0]&&z1===z2&&temPos(a)&&temPos(b)&&dist(a,b)<0.0001}
function grupos(l){const g=[];l.forEach((j,i)=>{const k=g.find(k=>k.some(o=>mesmoPredio(l[o],j)));if(k)k.push(i);else g.push([i])});return g.filter(k=>k.length>1)}
/* traz os trabalhos do mesmo prédio para logo depois do primeiro */
function juntos(l){const g=grupos(l),r=[],ja=new Set();l.forEach((j,i)=>{if(ja.has(i))return;const k=g.find(k=>k.includes(i))||[i];for(const o of k){ja.add(o);r.push(l[o])}});return r}
const tipoTxt=j=>j.tipo==="D"?"entrega":"coleta";
function juntoCom(i){const k=grupos(S.jobs).find(k=>k.includes(i));return k?k.filter(o=>o!==i).map(o=>`${o+1}. ${S.jobs[o].nome} (${tipoTxt(S.jobs[o])}, ${qtd(S.jobs[o])})`).join(" + "):""}
function predios(){return grupos(S.jobs).map(k=>k.map(o=>`${o+1} ${nm(S.jobs[o])} (${tipoTxt(S.jobs[o])} ${qtd(S.jobs[o])}${foraHora(S.jobs[o])?", "+horaCurta(S.jobs[o].hora):""})`).join(" + ")+" · "+ruaSemApto(S.jobs[k[0]].end).rua)}
const marca=s=>S.data+chave(s)+s.tipo;
function chave(j){return (j.num||"").replace(/\s/g,"")||String(j.nome||"").toLowerCase().trim()}
function mesclar(novos,substituir){if(substituir)S.jobs=[];for(const n of novos){const k=chave(n);const i=S.jobs.findIndex(j=>j.tipo===n.tipo&&(chave(j)===k||j.nome&&n.nome&&j.nome.toLowerCase()===n.nome.toLowerCase()));if(i<0)S.jobs.push(n);else{const o=S.jobs[i];if(o.end&&apto(o)&&!apto(n)&&mesmoPredio(o,n))n.end=o.end;const manter=o.pinManual&&o.end===n.end;S.jobs[i]={...o,...n,lat:manter?o.lat:n.lat,lon:manter?o.lon:n.lon,pinManual:manter}}}ordenar()}
function totais(){const t={eb:0,rb:0,ec:{},rc:{}};for(const j of S.jobs){const d=j.tipo==="D";if(d)t.eb+=+j.bins||0;else t.rb+=+j.bins||0;for(const [k,n] of Object.entries(j.caixas||{})){const o=d?t.ec:t.rc;o[k]=(o[k]||0)+(+n||0)}}return t}
function avisos(){const a=[];for(const j of S.jobs){const p=[];if(j.aviso)p.push(j.aviso.replace(/^\((.*)\)$/,"$1"));for(const [r,n] of j.reserva||[])if(!String(j.aviso||"").replace(/\D/g,"").includes(n))p.push("contato reserva: "+r+" "+fmt(n));if(foraHora(j))p.push((j.tipo==="D"?"entrega":"coleta")+" às "+horaCurta(j.hora));if(!temPos(j))p.push("endereço não achado no mapa, confira");if(p.length)a.push(nm(j)+": "+p.join("; "))}const dois=S.jobs.filter(j=>(j.tels||[]).length>1).map(nm);if(dois.length)a.push(dois.join(", ")+": mensagem vai para "+(dois.length>1?"os 2 números de cada":"os 2 números"));return a}

/* ---------- guardar no aparelho ---------- */
function salvar(){S.atualizado=Date.now();try{localStorage.setItem("rota-atual",JSON.stringify(S))}catch(_){}guardarHist()}
/* memória dos últimos 5 mapas (um por dia de rota) */
function hist(){try{return JSON.parse(localStorage.getItem("rota-hist")||"[]")}catch(_){return []}}
function guardarHist(){if(!S.jobs.length)return;let h=hist().filter(r=>r.data!==S.data);h.unshift(JSON.parse(JSON.stringify(S)));h.sort((a,b)=>(b.atualizado||0)-(a.atualizado||0));h=h.slice(0,5);try{localStorage.setItem("rota-hist",JSON.stringify(h))}catch(_){}mostrarHist()}
function mostrarHist(){const el=$("hist");if(!el)return;const h=hist();if(!h.length){el.innerHTML="";return}
 el.innerHTML=`<h3>Mapas anteriores</h3>`+h.map((r,i)=>{const d=dataBR(r.data||amanha()),ent=r.jobs.filter(j=>j.tipo==="D").length,col=r.jobs.length-ent,at=r.data===S.data;return `<button class="hb${at?" at":""}" data-h="${i}"><b>${esc(d.dia[0].toUpperCase()+d.dia.slice(1))}, ${esc(d.txt)}</b><span>${ent} entrega${ent!==1?"s":""} · ${col} coleta${col!==1?"s":""}${at?" · aberto agora":""}</span></button>`}).join("")}
function carregar(){try{const x=JSON.parse(localStorage.getItem("rota-atual")||"null");if(x&&x.jobs)S=x}catch(_){}}

/* ---------- imagens e vídeo ---------- */
function canvasDe(src,maxW){const w=src.videoWidth||src.naturalWidth||src.width,h=src.videoHeight||src.naturalHeight||src.height;const k=Math.min(1,maxW/w);const c=document.createElement("canvas");c.width=Math.round(w*k);c.height=Math.round(h*k);c.getContext("2d").drawImage(src,0,0,c.width,c.height);return c}
/* deixa o texto cinza/rosa bem escuro para o OCR */
function realcar(c){const k=1,o=document.createElement("canvas");o.width=Math.round(c.width*k);o.height=Math.round(c.height*k);const x=o.getContext("2d");x.imageSmoothingQuality="high";x.drawImage(c,0,0,o.width,o.height);const im=x.getImageData(0,0,o.width,o.height),d=im.data;
 for(let i=0;i<d.length;i+=4){const m=Math.min(d[i],d[i+1],d[i+2]),M=Math.max(d[i],d[i+1],d[i+2]);let v=m<185?0:255;if(M<90&&(d[i]+d[i+1]+d[i+2])<165)v=255;d[i]=d[i+1]=d[i+2]=v}
 x.putImageData(im,0,0);return o}
function assinatura(c){const t=document.createElement("canvas");t.width=24;t.height=48;const x=t.getContext("2d");x.drawImage(c,0,0,24,48);const d=x.getImageData(0,0,24,48).data;const g=[];for(let i=0;i<d.length;i+=4)g.push((d[i]+d[i+1]+d[i+2])/3);return g}
function difere(a,b){if(!a)return 99;let s=0;for(let i=0;i<a.length;i++)s+=Math.abs(a[i]-b[i]);return s/a.length}
async function deImagem(f){const u=URL.createObjectURL(f);try{const im=new Image();im.src=u;await im.decode();return canvasDe(im,1400)}finally{URL.revokeObjectURL(u)}}
async function deVideo(f){const v=document.createElement("video");v.muted=true;v.defaultMuted=true;v.playsInline=true;v.setAttribute("playsinline","");v.setAttribute("muted","");v.preload="auto";
 v.style.cssText="position:fixed;left:0;top:0;width:2px;height:2px;opacity:0;pointer-events:none";document.body.append(v);
 const u=URL.createObjectURL(f);v.src=u;v.load();
 const pl=v.play();
 await new Promise((ok,no)=>{if(v.readyState>=2)return ok();v.onloadeddata=ok;v.oncanplay=ok;v.onerror=()=>no(new Error("video"));setTimeout(ok,10000)});
 try{await pl}catch(_){}try{v.pause()}catch(_){}
 try{return await framesVideo(v)}finally{v.remove();URL.revokeObjectURL(u)}}
async function framesVideo(v){
 const dur=v.duration||0;if(!dur||!isFinite(dur))throw new Error("video");
 const n=Math.min(80,Math.max(4,Math.ceil(dur/0.5)));const out=[];let last=null;
 for(let i=0;i<n&&!parar;i++){status(`Lendo a gravação… ${Math.round(i/n*100)}%`);barra(i/n*0.2);
  await new Promise(r=>{const t=setTimeout(r,3000);v.onseeked=()=>{clearTimeout(t);r()};v.currentTime=Math.min(dur-0.05,(i+0.5)*dur/n)});
  const c=canvasDe(v,1200);const s=assinatura(c);if(difere(last,s)>4){out.push(c);last=s}}
 return out}

/* ---------- OCR + leitura dos cartões ---------- */
let worker=null,wnum=null;
async function ocr(canvas,onp){if(!worker){status("Preparando a leitura (só demora na primeira vez)…");worker=await Tesseract.createWorker("eng",1,{logger:m=>{if(m.status==="recognizing text"&&onp)onp(m.progress)}})}
 const rc=realcar(canvas);const r=await worker.recognize(rc);let txt=r.data.text;
 /* segunda leitura só dos telefones, com zoom e só números, para não errar dígito */
 try{const ws=(r.data.words||[]).filter(w=>/\d{3}.*\d{4}/.test(w.text)&&w.text.replace(/\D/g,"").length>=9);
  if(ws.length){if(!wnum){wnum=await Tesseract.createWorker("eng",1);await wnum.setParameters({tessedit_char_whitelist:"0123456789",tessedit_pageseg_mode:"7"})}
   for(const w of ws){const b=w.bbox,pad=8,cw=b.x1-b.x0+pad*2,ch=b.y1-b.y0+pad*2;const c=document.createElement("canvas");c.width=cw*3;c.height=ch*3;const x=c.getContext("2d");x.fillStyle="#fff";x.fillRect(0,0,c.width,c.height);x.imageSmoothingQuality="high";x.drawImage(rc,b.x0-pad,b.y0-pad,cw,ch,0,0,c.width,c.height);
    const d=(await wnum.recognize(c)).data.text.replace(/\D/g,"");const orig=w.text.match(/[\d\s().-]{9,}/);if(d.length===10&&orig)txt=txt.replace(orig[0].trim(),d)}}}catch(e){console.warn(e)}
 /* "5 l boxes" costuma ser lido como "51 boxes": se há um espaço de verdade antes do último risco, é 5 Large */
 try{const ws=r.data.words||[];ws.forEach((w,i)=>{const t=w.text.trim();if(!/^\d{1,2}[1lI|]$/.test(t)||!/^box/i.test((ws[i+1]||{}).text||"")||!espacoAntesDoFim(rc,w.bbox))return;
   txt=txt.replace(new RegExp("(^|\\s)"+t.replace("|","\\|")+"(?=\\s*box)","im"),"$1"+t.slice(0,-1)+" large")})}catch(e){console.warn(e)}
 return txt}
/* mede, na imagem, o vão antes do último caractere da palavra */
function espacoAntesDoFim(c,b){const w=b.x1-b.x0,h=b.y1-b.y0;if(w<4||h<4)return false;const d=c.getContext("2d").getImageData(b.x0,b.y0,w,h).data,tem=[];
 for(let x=0;x<w;x++){let n=0;for(let y=0;y<h;y++)if(d[(y*w+x)*4]<128)n++;tem.push(n>0)}
 let x=w-1;while(x>=0&&!tem[x])x--;while(x>=0&&tem[x])x--;let v=0;while(x>=0&&!tem[x]){x--;v++}return x>=0&&v>h*0.36}
const LIXO=/^(start a job|inventory|materials|other charges|additional services|sms sent|previous job|active job|dashboard|calendar|notification|poc mover app|special forces|assistance)\b/i;
function limpaNome(l){return l.replace(/assistance/ig,"").replace(/[^A-Za-zÀ-ÿ' .-]/g," ").replace(/\s+/g," ").trim().split(" ").filter(w=>/^[A-ZÀ-Ý][A-Za-zà-ÿ'.-]+$/.test(w)).join(" ").trim()}
function normEnd(t){t=t.replace(/\s+/g," ").replace(/\s+,/g,",").trim();const z=t.match(/^(.*?\b\d{5})\b/);if(z)t=z[1];
 t=t.replace(/,?\s*New York\s*,?\s*(New York|NY)\s*,?\s*(\d{5})$/i,", New York, NY $2").replace(/,?\s*(Brooklyn|Queens|Bronx|Staten Island|Long Island City|Jersey City|Hoboken)\s*,?\s*(NY|New York|NJ|New Jersey)\s*,?\s*(\d{5})$/i,(m,c,s,z)=>`, ${c}, ${/j/i.test(s)?"NJ":"NY"} ${z}`);return t}
/* segundo contato escrito nas instruções ("ligue para fulano (404) 555-0100") */
function acharReserva(ins,tels){const out=[];for(const m of ins.matchAll(/(?:\+?1[\s.-]?)?\(?\b(\d{3})\)?[\s.-]{0,3}(\d{3})[\s.-]{0,3}(\d{4})\b/g)){const n=m[1]+m[2]+m[3];if(tels.some(t=>t[1]===n)||out.some(t=>t[1]===n))continue;
 const a=ins.slice(0,m.index).match(/([A-ZÀ-Ý][a-zà-ÿ'-]+(?:\s+[A-ZÀ-Ý][a-zà-ÿ'-]+)?)\s*(?:at|on|is)?[\s,:(-]*$/);const nome=a?a[1].split(/\s+/).filter(w=>!/^(call|text|please|phone|cell|contact|number|mobile|tel|or|and|if|my|at)$/i.test(w)).join(" "):"";out.push([nome||"Contato reserva",n])}
 return out}
/* quantidade de bins em qualquer escrita: 10 Bins, 10-Bins, 10- bins, 10 bin, 10Bins, 10Bin, 10 x bins, (10) bins, Bins: 10 */
const SEP="[\\s\\-–—_~.:*x×()|]{0,4}";
const RB=new RegExp("(?<![\\d-])(\\d{1,3})"+SEP+"(?:plastic\\s*|moving\\s*)?bins?(?![a-z])","i"),RB2=/\bbins?\s*(?:[:=x×(–—-]|qty|quantity)+\s*(\d{1,3})\b(?!-?\d)/i;
/* o OCR às vezes troca 0 por O e 1 por l ou I */
function arrumaNum(t){return t.replace(/(^|[\s(])([\dOoIl|]{1,3})(?=[\s\-–—_~.]{0,3}(?:bins?|box(?:es)?)(?![a-z]))/gi,(m,a,n)=>/\d/.test(n)?a+n.replace(/[Oo]/g,"0").replace(/[Il|]/g,"1"):m)}
function acharBins(t){const m=t.match(RB)||t.match(RB2);return m?+m[1]:0}
/* caixas em qualquer escrita: 25 med boxes, 5 l boxes, 5 small boxes, 10 lg, 5 x-large, Medium: 30, med boxes: 25 */
const TAM=[["XL","extra[\\s-]*large|x[\\s-]*large|xlg?"],["Wardrobe","wardrobes?|wrdb"],["S","small|sml|sm|s"],["M","medium|med|md|m"],["L","large|lrg|lg|l"]];
const TAMS=TAM.map(x=>x[1]).join("|"),TAML="extra[\\s-]*large|x[\\s-]*large|xlg?|wardrobes?|wrdb|small|sml|sm|medium|med|md|large|lrg|lg";
const tamDe=t=>(TAM.find(x=>new RegExp("^(?:"+x[1]+")$","i").test(t.trim()))||["L"])[0];/* I, | e 1 sozinhos são o "l" mal lido */
const NCX="(?<![\\w.#/-])\\(?(\\d[\\dOo]{0,2})[\\s\\-–—_~.*x×()]{0,4}?",CXB="\\.?[\\s\\-–—]*(?:sized?[\\s\\-–—]*)?(?:moving\\s*|cardboard\\s*)?box(?:es)?(?![a-z])";
function acharCaixas(t,solto,letras){const cx={},soma=(k,n)=>{if(n>0)cx[k]=(cx[k]||0)+n},num=n=>+n.replace(/[Oo]/g,"0");
 const depois=new RegExp("\\b("+(letras?TAMS:TAML)+")\\b\\.?\\s*(?:box(?:es)?\\s*)?[:=–—-]\\s*(\\d{1,3})\\b","gi"),pri=t.match(new RegExp("(\\d[\\s\\-–—x×().]{0,4})?\\b("+(letras?TAMS:TAML)+")\\b(\\.?\\s*(?:box(?:es)?\\s*)?[:=]\\s*\\d)?","i"));
 /* "Medium: 30": o número vem depois do tamanho */
 if(pri&&(pri[3]||!pri[1])){const r=t.replace(depois,(m,k,n)=>{soma(tamDe(k),+n);return " "});if(Object.keys(cx).length)return {cx,resto:r}}
 /* "25 med boxes": o número vem antes */
 let r=t.replace(new RegExp(NCX+"("+TAMS+")"+CXB+"(?!\\s*[:=]\\s*\\d)","gi"),(m,n,k)=>{soma(tamDe(k),num(n));return " "});
 r=r.replace(/(?<![\w.#/-])(\d{1,3})\s+[I|!1]\s*box(?:es)?(?![a-z])/g,(m,n)=>{soma("L",+n);return " "});
 /* com outros tamanhos na lista, "51 boxes" solto é "5 l boxes" */
 if(Object.keys(cx).length)r=r.replace(/(?<![\w.#/-])(\d{1,2})[1lI|]\s*box(?:es)?(?![a-z])/g,(m,n)=>{soma("L",+n);return " "});
 if(solto)r=r.replace(new RegExp(NCX+"("+(letras?TAMS:TAML)+")\\b(?!\\s*[:=]\\s*\\d)","gi"),(m,n,k)=>{soma(tamDe(k),num(n));return " "});
 return {cx,resto:r}}
/* cartão "Other" do app do trabalho: o que fazer está escrito nas instruções */
const NPAL={a:1,an:1,one:1,two:2,three:3,four:4,five:5,six:6,seven:7,eight:8,nine:9,ten:10,eleven:11,twelve:12};
const palNum=t=>t.replace(/\b(a|one|two|three|four|five|six|seven|eight|nine|ten|eleven|twelve)\b(?=\s+(?:(?:empty|plastic|moving|small|medium|large)\s+){0,2}(?:bins?|box(?:es)?|blankets?)\b)/gi,m=>NPAL[m.toLowerCase()]);
const ehOther=(L,i)=>/\bOther\b\s*\W*$/.test(L[i])&&[i,i-1,i+1].some(k=>/\bcrew\b/i.test(L[k]||""));
/* só vira entrega quando a descrição fala em entregar e não em buscar */
const tipoOther=t=>/\b(deliver(y|ing)?|drop[\s-]*off|bring)\b/i.test(t)&&!/\b(pick(ing)?[\s-]*up|collect|retrieve|get back)\b/i.test(t)?"D":"P";
function acharExtra(t){const m=t.match(/(?:(\d{1,3})\s+)?(?:(?:moving|furniture|some|of|the)\s+)*\bblankets?\b/i);return m?(m[1]?m[1]+" ":"")+(m[1]==="1"?"blanket":"blankets"):""}
const contatos=j=>[...(j.tels||[]),...(j.reserva||[])];
function lerCartoes(texto){
 const L=texto.split("\n").map(l=>l.trim()).filter(Boolean);const sv0=[];L.forEach((l,i)=>{if(/\b(Bin|Box)\s*(Delivery|Pick\s*-?\s*U[pP])\b/.test(l)||ehOther(L,i))sv0.push(i)});
 const ix=sv0.map(i=>{let a=i,nome=false;for(let k=i-1;k>=Math.max(0,i-3);k--){if(/#\s*\d{6,8}\s*-\s*\d/.test(L[k])){a=k;break}if(/^crew/i.test(L[k])&&!nome){a=k;continue}if(!nome&&/^[A-ZÀ-Ý][a-zà-ÿ'.-]+(\s+[A-ZÀ-Ý][A-Za-zà-ÿ'.-]+)+/.test(L[k])&&!/\d/.test(L[k].slice(0,20))){a=k;nome=true;continue}break}return a});
 const out=[];
 ix.forEach((a,k)=>{const seg=L.slice(a,k+1<ix.length?ix[k+1]:L.length);const all=seg.join("\n");
  const outro=seg.some((_,i)=>i<6&&ehOther(seg,i));const mn=all.match(/#\s*(\d{6,8})\s*-\s*(\d)/);const j={num:"",nome:"",tipo:"D",hora:"",tels:[],end:"",bins:0,caixas:{},aviso:"",lat:null,lon:null};
  for(let i=0;i<Math.min(seg.length,4);i++){if(/job time/i.test(seg[i]))break;if(/#\s*\d{6}|^crew/i.test(seg[i]))continue;const n=limpaNome(seg[i].replace(/\b(Bin|Box)\s*(Delivery|Pick\s*-?\s*U[pP]).*$/,""));if(n.length>=3){j.nome=n;break}}
  const sv=all.match(/\b(Bin|Box)\s*(Delivery|Pick\s*-?\s*Up)/i);if(sv&&!outro){j.tipo=/pick/i.test(sv[2])?"P":"D";j.caixa=/box/i.test(sv[1])}
  const h=all.match(/(\d{1,2})\s*[:.]\s*(\d{2})\s*([AP])\s*M/i);if(h)j.hora=`${+h[1]}:${h[2]} ${h[3].toUpperCase()}M`;
  const ci=seg.findIndex(l=>/customer|phones/i.test(l)),ai=seg.findIndex(l=>/^(pickup|pick up|delivery)\s*[:;]/i.test(l)||/\b(pickup|delivery)\s*:/i.test(l));
  const zona=seg.slice(ci<0?0:ci,ai<0?seg.length:ai+1).join("\n");
  for(const m of zona.matchAll(/(?:\+?1[\s-]?)?(\(?\d{3}\)?[\s.-]?\d{3}[\s.-]?\d{4})([A-Za-z]{2,})?/g)){const n=m[1].replace(/\D/g,"");if(n.length===10&&!j.tels.some(t=>t[1]===n)){const r=m[2]&&!/^(pickup|delivery|phones|customer)$/i.test(m[2])?m[2]:"";j.tels.push([r,n])}}
  if(ai>=0){let t=seg[ai].replace(/^.*?\b(pickup|pick up|delivery)\s*[:;]\s*/i,"");for(let i=ai+1;i<seg.length&&!/\b\d{5}\b/.test(t);i++){if(/special|instructions|customer/i.test(seg[i]))break;t+=" "+seg[i]}j.end=normEnd(t)}
  const si=seg.findIndex(l=>/special\s*instruct/i.test(l));let ins=si<0?"":seg.slice(si).filter(l=>!LIXO.test(l)&&!/^\d{1,2}:\d{2}/.test(l)).join(" ").replace(/special\s*instructions\s*:?/i,"").replace(/lead\s*comments\s*:?/ig," ");
  {const k=ins.search(/Job Time|Crew\s*I[dD]|Customer\s*phones|Assistance|Total\s*Balance|\b(Bin|Box)\s*(Delivery|Pick\s*-?\s*U[pP])\b/);if(k>=0)ins=ins.slice(0,k)}
  {const k=ins.search(/start a job|[it]nvent[o0]r|materials|other char|additional serv|previous job|sms sent|active job|dashboard/i);if(k>=0)ins=ins.slice(0,k)}
  if(outro){j.tipo=tipoOther(ins);j.extra=acharExtra(palNum(ins))}
  j.reserva=acharReserva(ins,j.tels);
  if(faltaApto(j)){const m=ins.match(/(?:\b(?:apt|apartment|unit)\b\.?|#)\s*#?\s*(\d{1,4}[A-Za-z]?|[A-Za-z]\d{1,3}|PH\w{0,3})\b(?![-\d])/i);if(m)j.end=porApto(j.end,m[1].toUpperCase())}
  const ac=acharCaixas(ins,j.caixa),cx=ac.cx,insT=ins;ins=arrumaNum(ac.resto);j.bins=acharBins(outro?palNum(ins):ins);
  if(!Object.keys(cx).length&&j.caixa){const m=ins.match(/(\d+)[\s\-–—]*box(?:es)?(?![a-z])/i);if(m)cx.Cx=+m[1]}
  if(j.caixa)j.bins=Object.keys(cx).length?0:j.bins;j.caixas=Object.fromEntries(CX.filter(k=>cx[k]).map(k=>[k,cx[k]]));
  let resto=ins.replace(/[‘’`]/g,"'").replace(/\b(delivery|pick[\s-]*up)\s*(of)?\s*(?=\(?\d{1,3}[\s\-–—_~.:*x×()|]{0,4}(bin|box))/ig,"").replace(/(?<![\d-])\(?\d{1,3}[\s\-–—_~.:*x×()|]{0,4}(plastic|moving|small|medium|large|wardrobe)?[\s\-–—]*(bins?|box(es)?)(?![a-z])\s*[:)]?/ig,"").replace(/\bbins?\s*[:=(–—-]+\s*\d{1,3}\b\)?/ig,"").replace(/(zip ties|paper tags|packing paper|tape|\|)/ig," ").replace(/\b(small|medium|large|extra large|xl)\s*[:\-]\s*\d+/ig,"").replace(/[^\w()'.,:/ -]/g," ");
  resto=resto.split(/(?<=[.)])\s+/).filter(s=>!/advised|scheduled for|prior to the move|suggested amount|sold to customer/i.test(s)).join(" ").replace(/\s+/g," ").replace(/^[\s,.:;-]+|[\s,.:;-]+$/g,"").trim();
  resto=resto.replace(/\b(delivery|pick\s*up)\s+of\b/ig," ").split(" ").filter(w=>w&&!/^[^A-Za-z0-9()]+$/.test(w)&&!/^#?\d{1,2}$|\d{6,8}-\d/.test(w)&&!(/^[A-Za-z]{1,2}$/.test(w)&&!/^(no|me|on|is|to|at|in|of|up|be|my|we|do|it|or|by|if|as|so|am|pm)$/i.test(w))).join(" ").trim();
  const av=[];{const m=j.caixa&&!cx.Cx&&insT.match(/(?<![\w.#/-])(\d{1,3})\s*box(?:es)?(?![a-z])/i),tot=cxTot(cx);if(m&&tot&&+m[1]!==tot&&!/[1]$/.test(m[1]))av.push("conferir caixas: "+m[1]+" sem tamanho")}if(j.caixa&&/packing paper|tape/i.test(insT))av.push("levar papel e fita");resto=resto.replace(/^[(\s]+(?=[^)]*$)/,"").replace(/\(\s*\)/g,"").trim();if((resto.match(/[A-Za-z]{3,}/g)||[]).length>=2)av.push(resto.slice(0,160));j.aviso=av.join("; ");delete j.caixa;
  out.push(j)});
 return out}
function lev(a,b){a=a.toLowerCase();b=b.toLowerCase();const m=a.length,n=b.length;if(!m||!n)return Math.max(m,n);let p=[...Array(n+1).keys()];for(let i=1;i<=m;i++){const c=[i];for(let j=1;j<=n;j++)c[j]=Math.min(p[j]+1,c[j-1]+1,p[j-1]+(a[i-1]===b[j-1]?0:1));p=c}return p[n]}
const parecido=(a,b)=>a&&b&&lev(a,b)<=Math.max(2,Math.floor(Math.max(a.length,b.length)*0.25));
const ruaZip=e=>{const z=(e.match(/\b\d{5}\b/)||[""])[0];const n=(e.match(/^\s*(\d+)/)||[,""])[1];return n&&z?n+"|"+z:""};
function moda(vals){const c=new Map();for(const v of vals)if(v!==""&&v!=null)c.set(v,(c.get(v)||0)+1);let best="",bc=0;for(const [v,n] of c)if(n>bc){bc=n;best=v}return best}
/* junta o mesmo cliente lido em vários prints/quadros e escolhe o valor que mais aparece */
function juntar(lista){const gr=[];
 /* clientes diferentes no mesmo prédio, ou entrega e coleta do mesmo cliente, são trabalhos separados */
 for(const j of lista){const mt=gr.filter(g=>g[0].tipo===j.tipo);let g=mt.find(g=>g.some(o=>o.tels.some(t=>j.tels.some(u=>u[1]===t[1]))||parecido(o.nome,j.nome)));
  if(!g&&ruaZip(j.end)){const c=mt.filter(g=>g.some(o=>ruaZip(o.end)===ruaZip(j.end))&&(!j.nome||!g.some(o=>o.nome)));if(c.length>1)continue;g=c[0]}
  if(g)g.push(j);else gr.push([j])}
 const out=[];
 for(const g of gr){const j={num:moda(g.map(o=>o.num)),nome:moda(g.map(o=>o.nome)),tipo:moda(g.map(o=>o.tipo))||"D",hora:moda(g.map(o=>o.hora)),end:moda(g.map(o=>o.end).filter(e=>/\d{5}/.test(e)))||moda(g.map(o=>o.end)),
   bins:+moda(g.map(o=>o.bins).filter(Boolean))||0,caixas:JSON.parse(moda(g.map(o=>JSON.stringify(o.caixas)).filter(c=>c!=="{}"))||"{}"),aviso:(()=>{const c=new Map();for(const o of g)if(o.aviso)c.set(o.aviso,(c.get(o.aviso)||0)+1);let b="",n=0;for(const [v,k] of c)if(k>n||(k===n&&v.length<b.length)){n=k;b=v}return n>=2||g.length<=2?b:""})(),extra:moda(g.map(o=>o.extra||"")),reserva:JSON.parse(moda(g.map(o=>JSON.stringify(o.reserva||[])).filter(c=>c!=="[]"))||"[]"),lat:null,lon:null};
  const vt=new Map();for(const o of g)for(const [r,n] of o.tels){const v=vt.get(n)||{n,r:"",c:0};v.c++;if(r&&!/^Número/.test(r)&&r!==String(o.nome).split(" ")[0])v.r=r;vt.set(n,v)}
  const mx=Math.max(0,...[...vt.values()].map(v=>v.c));let tl=[...vt.values()].filter(v=>v.c>=Math.ceil(mx*0.5)).sort((a,b)=>b.c-a.c);
  tl=tl.filter((v,i)=>!tl.slice(0,i).some(w=>lev(w.n,v.n)<=1));
  j.tels=tl.map((v,i)=>[v.r||(tl.length>1?"Número "+(i+1):(j.nome.split(" ")[0]||"Cliente")),v.n]);
  if(j.end&&!apto(j)){const c=moda(g.filter(o=>ruaZip(o.end)&&ruaZip(o.end)===ruaZip(j.end)&&apto(o)).map(o=>o.end));if(c)j.end=c}
  if(!j.hora)j.hora=j.tipo==="P"?"12:00 PM":"8:00 AM";
  if(j.nome&&(j.end||j.tels.length)&&!/dashboard|calendar|notification|customer|active job/i.test(j.nome))out.push(j)}
 return out}

/* ---------- endereço -> posição ---------- */
function ruaSemApto(e){const [rua,...r]=e.split(",");const z=(e.match(/\b(\d{5})\b/)||[])[1]||"";const s=rua.replace(/\s+(apt|apartment|unit|suite|ste|fl|floor|#)?\s*[#]?\s*[0-9]{0,4}[A-Za-z]?\d*$/i,m=>/^\s*\d+[A-Za-z]?\s*$/.test(m)||/apt|unit|suite|fl|#/i.test(m)||/^\s*\d*[A-Za-z]\d*$/.test(m)?"":m);return {rua:s.trim()||rua.trim(),zip:z,resto:r.join(",")}}
async function geo(end){if(!end)return null;const {rua,zip}=ruaSemApto(end);
 const tenta=async q=>{try{const r=await fetch("https://geosearch.planninglabs.nyc/v2/search?size=1&text="+encodeURIComponent(q));const d=await r.json();const f=d.features&&d.features[0];if(f&&f.properties&&(f.properties.confidence||0)>=0.6){const [lon,lat]=f.geometry.coordinates;return {lat,lon}}}catch(_){}return null};
 let p=await tenta(rua+", New York, NY "+zip)||await tenta(end);
 if(!p){try{const r=await fetch("https://nominatim.openstreetmap.org/search?format=json&limit=1&countrycodes=us&q="+encodeURIComponent(rua+" "+zip));const d=await r.json();if(d[0])p={lat:+d[0].lat,lon:+d[0].lon}}catch(_){}}
 return p}

/* ---------- ler os arquivos ---------- */
async function ler(substituir){if(!files.length)return;if(!window.Tesseract){status("Sem internet para carregar o leitor. Tente de novo.");return}
 parar=false;setBusy(true);barra(0);
 try{let cvs=[];for(const f of files){if(parar)break;if(f.type.startsWith("video")||/\.(mov|mp4|m4v)$/i.test(f.name))cvs=cvs.concat(await deVideo(f));else cvs.push(await deImagem(f))}
  if(!cvs.length){status("Não consegui abrir esses arquivos.");return}
  let lidos=[];for(let i=0;i<cvs.length&&!parar;i++){const base=0.2+0.6*i/cvs.length;status(`Lendo os trabalhos… imagem ${i+1} de ${cvs.length}`);
   const t=await ocr(cvs[i],p=>barra(base+0.6*p/cvs.length));lidos=lidos.concat(lerCartoes(t))}
  if(parar){status("Parado.");return}
  const novos=juntar(lidos);if(!novos.length){status("Não achei trabalhos nessas imagens. Mande prints com os cartões abertos (com o número #, nome e endereço).");return}
  for(let i=0;i<novos.length;i++){status(`Achando os endereços no mapa… ${i+1} de ${novos.length}`);barra(0.8+0.2*i/novos.length);const p=await geo(novos[i].end);if(p){novos[i].lat=p.lat;novos[i].lon=p.lon}}
  if(substituir&&!dataEscolhida){S.data=amanha();$("dt").value=S.data}dataEscolhida=false;
  mesclar(novos,substituir);salvar();barra(1);
  const sem=novos.filter(j=>!temPos(j)).length;
  const dr=dataBR(S.data);status(`Pronto para ${dr.dia}, ${dr.txt}: ${novos.length} trabalho${novos.length>1?"s":""} lido${novos.length>1?"s":""}. Rota com ${S.jobs.length} parada${S.jobs.length>1?"s":""}.${sem?`\n${sem} endereço${sem>1?"s":""} não ${sem>1?"foram achados":"foi achado"} no mapa: confira na aba Editar.`:""}${grupos(S.jobs).length?"\nMesmo prédio, fazer juntos: "+predios().join("; ")+".":""}\nConfira os dados na aba Editar.`);
  files=[];$("fl").value="";$("flt").textContent="";await tudo();aba("mapa")}
 catch(e){console.error(e);status(e&&e.message==="video"?"Não consegui abrir essa gravação. Tente mandar prints.":"Deu um erro na leitura. Tente de novo ou mande prints em vez da gravação.")}
 finally{setBusy(false);setTimeout(()=>$("bar").hidden=true,800)}}
function status(t){$("st").textContent=t}
function barra(v){$("bar").hidden=false;$("bari").style.width=Math.round(Math.min(1,v)*100)+"%"}
function setBusy(b){$("bNova").disabled=$("bAdd").disabled=b||!files.length;$("bPara").hidden=!b;$("fl").disabled=b}

/* ---------- desenhar o mapa ---------- */
const tiles={};
function tile(x,y){const k=x+"_"+y;if(!tiles[k])tiles[k]=new Promise(r=>{const im=new Image();im.crossOrigin="anonymous";im.onload=()=>r(im);im.onerror=()=>{const i2=new Image();i2.crossOrigin="anonymous";i2.onload=()=>r(i2);i2.onerror=()=>r(null);i2.src=`https://a.basemaps.cartocdn.com/rastertiles/voyager/${Z}/${x}/${y}.png`};im.src=`https://tile.openstreetmap.org/${Z}/${x}/${y}.png`});return tiles[k]}
function rr(x,c,a,b,w,h,r){x.beginPath();x.roundRect?x.roundRect(a,b,w,h,r):x.rect(a,b,w,h);if(c){x.fillStyle=c;x.fill()}}
function inter(a,b){const w=Math.min(a.x+a.w,b.x+b.w)-Math.max(a.x,b.x),h=Math.min(a.y+a.h,b.y+b.h)-Math.max(a.y,b.y);return w>0&&h>0?w*h:0}
function wrap(x,t,maxW){const ws=t.split(" "),ls=[];let l="";for(const w of ws){const s=l?l+" "+w:w;if(x.measureText(s).width>maxW&&l){ls.push(l);l=w}else l=s}if(l)ls.push(l);return ls}
const FN="Inter,system-ui,-apple-system,Helvetica,Arial,sans-serif";
/* ---------- nomes no mapa: perto do ponto e sempre ligados a ele por uma linha ---------- */
function toca(a,b,r,f=0){/* a linha a-b passa pela caixa r (com folga f)? */
 let t0=0,t1=1;const dx=b[0]-a[0],dy=b[1]-a[1];
 for(const [p,q] of [[-dx,a[0]-r.x+f],[dx,r.x+r.w+f-a[0]],[-dy,a[1]-r.y+f],[dy,r.y+r.h+f-a[1]]]){if(!p){if(q<0)return false;continue}const t=q/p;if(p<0)t0=Math.max(t0,t);else t1=Math.min(t1,t);if(t0>t1)return false}
 return true}
function cruza(a,b,c,d){const o=(p,q,r)=>(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]);return o(a,b,c)*o(a,b,d)<0&&o(c,d,a)*o(c,d,b)<0}
/* linha do ponto até a caixa do nome */
function linhaDe(d,r){const lim=(v,a,b)=>Math.max(a,Math.min(b,v));return [[d.dx,d.dy],[lim(d.dx,r.x+16,r.x+r.w-16),lim(d.dy,r.y+16,r.y+r.h-16)]]}
/* bolinhas quase no mesmo lugar: afasta só o bastante para aparecerem as duas */
function separar(dots,fixos){const M=46;for(let v=0;v<60;v++){let mexeu=false;for(let i=0;i<dots.length;i++)for(let k=i+1;k<dots.length;k++){const a=dots[i],b=dots[k],fa=fixos.has(a),fb=fixos.has(b);if(fa&&fb)continue;let ux=b.dx-a.dx,uy=b.dy-a.dy,l=Math.hypot(ux,uy);if(l>=M-.5)continue;if(l<.5){ux=1;uy=0;l=1e-6}else{ux/=l;uy/=l}const e=M-l,ea=fa?0:fb?e:e/2,eb=e-ea;a.dx-=ux*ea;a.dy-=uy*ea;b.dx+=ux*eb;b.dy+=uy*eb;mexeu=true}if(!mexeu)break}}
function colocar(dots,fixos,W,H){
 const bol=dots.map(d=>{const r=fixos.has(d)?31:24;return {x:d.dx-r,y:d.dy-r,w:r*2,h:r*2}});
 const cand=dots.map((d,i)=>{const out=[];for(const g of [48,64,86,112,144,184,232,290,360,440]){const X=d.bw/2+g,Y=d.bh/2+g,ps=[];
   for(const f of [0,-.35,.35,-.7,.7,-1,1])ps.push([X,Y*f],[-X,Y*f]);for(const f of [0,-.25,.25,-.5,.5,-.75,.75])ps.push([X*f,-Y],[X*f,Y]);
   ps.forEach(([ox,oy],k)=>{const r={x:d.dx+ox-d.bw/2,y:d.dy+oy-d.bh/2,w:d.bw,h:d.bh};if(r.x<4||r.x+r.w>W-4||r.y<4||r.y+r.h>H-34)return;
    const ln=linhaDe(d,r);let c=k*.5+g*2;bol.forEach((b,o)=>{const a=inter(r,b);if(a)c+=2e4+a*20;if(o!==i&&toca(ln[0],ln[1],b))c+=2e4});out.push({r,ln,c})})}
   if(!out.length)out.push({r:{x:Math.max(4,Math.min(W-4-d.bw,d.dx+30)),y:Math.max(4,Math.min(H-34-d.bh,d.dy-d.bh/2)),w:d.bw,h:d.bh},ln:null,c:0});out.forEach(o=>o.ln=o.ln||linhaDe(d,o.r));return out});
 const par=(a,b)=>{let c=0;const v=inter({x:a.r.x-5,y:a.r.y-5,w:a.r.w+10,h:a.r.h+10},b.r);if(v)c+=5e4+v*20;if(toca(a.ln[0],a.ln[1],b.r,4))c+=3e4;if(toca(b.ln[0],b.ln[1],a.r,4))c+=3e4;if(cruza(a.ln[0],a.ln[1],b.ln[0],b.ln[1]))c+=2e4;return c};
 const n=dots.length,ids=dots.map((_,i)=>i);let melhor=null,mc=Infinity;
 const ordens=[ids,ids.slice().reverse(),ids.slice().sort((a,b)=>dots[a].dy-dots[b].dy),ids.slice().sort((a,b)=>dots[b].dy-dots[a].dy),ids.slice().sort((a,b)=>dots[a].dx-dots[b].dx),ids.slice().sort((a,b)=>dots[b].dx-dots[a].dx)];
 for(const od of ordens){const e=Array(n).fill(null);
  for(let v=0;v<8;v++){let mudou=false;for(const i of od){let b=null,bc=Infinity;for(const c of cand[i]){let t=c.c;for(let k=0;k<n&&t<bc;k++)if(k!==i&&e[k])t+=par(c,e[k]);if(t<bc){bc=t;b=c}}if(b!==e[i]){e[i]=b;mudou=true}}if(!mudou)break}
  let t=0;for(let i=0;i<n;i++){t+=e[i].c;for(let k=i+1;k<n;k++)t+=par(e[i],e[k])}if(t<mc){mc=t;melhor=e}}
 dots.forEach((d,i)=>{d.box=melhor[i].r;d.linha=melhor[i].ln})}

async function desenhar(){const W=2290,H=1624,MW=1240;const cv=document.createElement("canvas");cv.width=W;cv.height=H;const x=cv.getContext("2d");
 x.fillStyle="#f6f6f8";x.fillRect(0,0,W,H);
 const pts=S.jobs.map((j,i)=>({j,i})).filter(o=>temPos(o.j)).map(o=>{const [px,py]=merc(o.j.lat,o.j.lon);return {...o,px,py}});
 let s=1,cx,cy;
 if(pts.length){const xs=pts.map(p=>p.px),ys=pts.map(p=>p.py);s=Math.min(1,(MW-700)/Math.max(Math.max(...xs)-Math.min(...xs),1),(H-200)/Math.max(Math.max(...ys)-Math.min(...ys),1));cx=(Math.max(...xs)+Math.min(...xs))/2;cy=(Math.max(...ys)+Math.min(...ys))/2}
 else{[cx,cy]=merc(40.754,-73.984)}
 const sw=MW/s,sh=H/s,sx=cx-sw/2,sy=cy-sh/2;view={sx,sy,s,MW,H};
 x.save();x.beginPath();x.rect(0,0,MW,H);x.clip();x.fillStyle="#aad3df";x.fillRect(0,0,MW,H);
 const ps=[];for(let tx=Math.floor(sx/256);tx<=Math.floor((sx+sw)/256);tx++)for(let ty=Math.floor(sy/256);ty<=Math.floor((sy+sh)/256);ty++)ps.push(tile(tx,ty).then(im=>{if(im)x.drawImage(im,(tx*256-sx)*s,(ty*256-sy)*s,256*s+1,256*s+1)}));
 await Promise.all(ps);
 const dots=pts.map(p=>({...p,dx:(p.px-sx)*s,dy:(p.py-sy)*s}));const gs=grupos(S.jobs).map(k=>k.map(i=>dots.find(d=>d.i===i)).filter(Boolean)).filter(k=>k.length>1);for(const k of gs){const mx=k[0].dx,my=k[0].dy;k.forEach((d,q)=>{d.dx=mx+(q-(k.length-1)/2)*46;d.dy=my})}const fixos=new Set(gs.flat());separar(dots,fixos);
 for(const d of dots){d.c=d.j.tipo==="D"?D:P;d.q=qtd(d.j)+(foraHora(d.j)?" · "+horaCurta(d.j.hora):"");x.font=`800 38px ${FN}`;const w1=x.measureText(d.j.nome).width;x.font=`800 34px ${FN}`;const w2=x.measureText(d.q).width;d.bw=Math.max(w1,w2)+28;d.bh=88}
 colocar(dots,fixos,MW,H);
 x.lineCap="round";for(const [cor,lw] of [["#fff",11],[null,5]])for(const d of dots){x.beginPath();x.moveTo(...d.linha[0]);x.lineTo(...d.linha[1]);x.lineWidth=lw;x.strokeStyle=cor||d.c;x.stroke()}
 view.hits=dots.map(d=>({i:d.i,b:d.box,x:d.dx,y:d.dy}));
 for(const d of dots){const b=d.box;x.shadowColor="rgba(0,0,0,.25)";x.shadowBlur=6;x.shadowOffsetY=2;rr(x,"#fff",b.x,b.y,b.w,b.h,8);x.shadowColor="transparent";x.shadowBlur=0;x.shadowOffsetY=0;x.lineWidth=4;x.strokeStyle=d.c;rr(x,null,b.x,b.y,b.w,b.h,8);x.stroke();
  x.fillStyle="#111";x.font=`800 38px ${FN}`;x.fillText(d.j.nome,b.x+14,b.y+40);x.fillStyle=d.c;x.font=`800 34px ${FN}`;x.fillText(d.q,b.x+14,b.y+77)}
 for(const k of gs){const a=k[0],b=k[k.length-1];rr(x,VD,a.dx-31,a.dy-31,b.dx-a.dx+62,62,31)}
 for(const d of dots){x.beginPath();x.arc(d.dx,d.dy,21,0,7);x.fillStyle=d.c;x.fill();x.lineWidth=3;x.strokeStyle="#fff";x.stroke();x.fillStyle="#fff";x.font=`800 22px ${FN}`;x.textAlign="center";x.textBaseline="middle";x.fillText(String(d.i+1),d.dx,d.dy+1);x.textAlign="left";x.textBaseline="alphabetic"}
 x.fillStyle="rgba(255,255,255,.85)";x.fillRect(MW-210,H-30,206,26);x.fillStyle="#333";x.font=`18px ${FN}`;x.fillText("© OpenStreetMap",MW-200,H-11);x.restore();
 const dt=dataBR(S.data||amanha()),t=totais(),av=avisos(),pr=predios(),emG=new Set(grupos(S.jobs).flat());const ent=S.jobs.map((j,i)=>({j,i})).filter(o=>o.j.tipo==="D"),col=S.jobs.map((j,i)=>({j,i})).filter(o=>o.j.tipo==="P");
 const X=MW+40,PW=W-X-40,LB=H-150;x.fillStyle="#fff";x.fillRect(MW,0,W-MW,H);
 const dia=dt.dia[0].toUpperCase()+dt.dia.slice(1);
 for(const f of [1,.93,.86,.8,.74,.68,.62,.56,.5]){const ops=[];let y=40;const F=n=>Math.round(n*f);
  const txt=(t,sz,c,w,xx,yy,al)=>ops.push(()=>{x.fillStyle=c;x.font=`${w} ${sz}px ${FN}`;x.textAlign=al||"left";x.fillText(t,xx,yy);x.textAlign="left"});
  y+=F(70);txt(`${dia}, ${dt.txt}`,F(74),"#111",800,X,y);y+=F(42);txt("Crew #019 · Piece of Cake",F(34),"#666",600,X,y);
  y+=F(66);{const yy=y;ops.push(()=>{x.font=`800 ${F(52)}px ${FN}`;let xx=X;for(const [t,c] of [[ent.length+" delivery",D],[" and ","#111"],[col.length+" pick up",P]]){x.fillStyle=c;x.fillText(t,xx,yy);xx+=x.measureText(t).width}})}y+=F(30);
  /* totais: dois blocos */
  const ecl=cxLista(t.ec),bh=F(150)+ecl.length*F(88),bw=(PW-F(20))/2,ty=y;
  ops.push(()=>{for(const [k,c,l,v,cl] of [[0,D,"ENTREGAR",t.eb,ecl],[1,P,"RECOLHER",t.rb,[]]]){const bx=X+k*(bw+F(20));rr(x,c,bx,ty,bw,bh,F(18));x.fillStyle="#fff";x.font=`800 ${F(28)}px ${FN}`;x.fillText(l,bx+F(24),ty+F(44));
    const big=(n,u,yy)=>{x.font=`800 ${F(72)}px ${FN}`;x.fillText(String(n),bx+F(24),yy);const nw=x.measureText(String(n)).width;x.font=`800 ${F(40)}px ${FN}`;x.fillText(" "+u,bx+F(24)+nw,yy)};
    big(v,"bins",ty+F(122));cl.forEach(([n,u],q)=>big(n,u,ty+F(122)+(q+1)*F(88)))}});
  y+=bh+F(26);
  const rows=[];const lista=(tit,c,arr)=>{if(!arr.length)return;y+=F(68);txt(tit,F(46),c,800,X,y);y+=F(10);
   for(const o of arr){y+=F(68);rows.push({i:o.i,b:{x:X,y:y-F(50),w:PW,h:F(64)}});const yy=y,q=qtd(o.j)+(foraHora(o.j)?" · "+horaCurta(o.j.hora):"");
    ops.push(()=>{x.beginPath();x.arc(X+F(26),yy-F(15),F(26),0,7);x.fillStyle=c;x.fill();if(emG.has(o.i)){x.lineWidth=F(8);x.strokeStyle=VD;x.stroke()}x.fillStyle="#fff";x.font=`800 ${F(28)}px ${FN}`;x.textAlign="center";x.fillText(String(o.i+1),X+F(26),yy-F(5));x.textAlign="left";
     x.font=`800 ${F(42)}px ${FN}`;x.fillStyle=c;const qw=x.measureText(q).width;x.textAlign="right";x.fillText(q,X+PW,yy);x.textAlign="left";
     x.fillStyle="#111";x.font=`700 ${F(44)}px ${FN}`;let nmx=o.j.nome;const maxw=PW-F(68)-qw-F(20);while(x.measureText(nmx).width>maxw&&nmx.length>3)nmx=nmx.slice(0,-2)+"…";x.fillText(nmx,X+F(68),yy)});
    y+=F(4)}};
  lista(ent.every(o=>mins(o.j.hora)<720)?"Entregas · antes do meio-dia":"Entregas",D,ent);lista("Coletas",P,col);
  if(pr.length){y+=F(34);x.font=`700 ${F(36)}px ${FN}`;const ls=pr.flatMap(a=>wrap(x,"• "+a,PW-F(48)));const ab=y,ah=F(72)+ls.length*F(48)+F(18);
   ops.push(()=>{rr(x,VD,X,ab,PW,ah,F(18));x.fillStyle="#fff";x.font=`800 ${F(40)}px ${FN}`;x.fillText("Mesmo prédio · fazer juntos",X+F(24),ab+F(48));x.font=`700 ${F(36)}px ${FN}`;ls.forEach((l,k)=>x.fillText(l,X+F(24),ab+F(102)+k*F(48)))});y+=ah}
  const rf=S.jobs.flatMap(j=>ruaDe(j).map(t=>nm(j)+": "+t));
  if(rf.length){y+=F(pr.length?20:34);x.font=`700 ${F(36)}px ${FN}`;const ls=rf.flatMap(a=>wrap(x,"• "+a,PW-F(48)));const ab=y,ah=F(72)+ls.length*F(48)+F(18);
   ops.push(()=>{rr(x,VR,X,ab,PW,ah,F(18));x.fillStyle="#fff";x.font=`800 ${F(40)}px ${FN}`;x.fillText("Rua pode estar fechada",X+F(24),ab+F(48));x.font=`700 ${F(36)}px ${FN}`;ls.forEach((l,k)=>x.fillText(l,X+F(24),ab+F(102)+k*F(48)))});y+=ah}
  if(av.length){y+=F(pr.length||rf.length?20:34);x.font=`600 ${F(36)}px ${FN}`;const ls=av.flatMap(a=>wrap(x,"• "+a,PW-F(48)));const ab=y,ah=F(72)+ls.length*F(48)+F(18);
   ops.push(()=>{rr(x,"#fff4cc",X,ab,PW,ah,F(18));x.fillStyle="#7a5600";x.font=`800 ${F(40)}px ${FN}`;x.fillText("Avisos",X+F(24),ab+F(48));x.fillStyle="#2a2200";x.font=`600 ${F(36)}px ${FN}`;ls.forEach((l,k)=>x.fillText(l,X+F(24),ab+F(102)+k*F(48)))});y+=ah}
  if(y<LB-10||f===.5){ops.forEach(o=>o());view.rows=rows;break}}
 rr(x,"#111",X,H-130,PW,96,18);x.fillStyle="#fff";x.font=`700 26px ${FN}`;x.fillText("Rota e mensagens (abrir no Safari):",X+24,H-90);x.font=`800 30px ${FN}`;x.fillText(APP_URL,X+24,H-52);
 cv.alvos=[...dots.flatMap(d=>[{j:d.j,b:d.box},{j:d.j,b:{x:d.dx-22,y:d.dy-22,w:44,h:44}}]),...(view.rows||[]).map(o=>({j:S.jobs[o.i],b:o.b}))];
 return cv}
let alvos=null;
/* zoom só do mapa: a página não aumenta, então as outras telas ficam sempre no tamanho normal */
const zm={k:1,x:0,y:0,fim:0};
function zAplica(){const c=$("mz"),im=$("mimg"),w=c.clientWidth,h0=w*(im.naturalHeight/im.naturalWidth||.709);zm.k=Math.max(1,Math.min(7,zm.k));if(zm.k<1.04)zm.k=1;
 const h=Math.min(h0*zm.k,Math.max(h0,innerHeight*.72));zm.x=Math.min(0,Math.max(w-w*zm.k,zm.x));zm.y=Math.min(0,Math.max(h-h0*zm.k,zm.y));
 const z=zm.k>1;c.style.height=z?h+"px":"";c.classList.toggle("zoom",z);im.style.transform=z?`translate(${zm.x}px,${zm.y}px) scale(${zm.k})`:"";$("mzx").hidden=!z}
function zVolta(){zm.k=1;zm.x=zm.y=0;zAplica()}
{const c=$("mz");let g=null;const pt=t=>{const r=c.getBoundingClientRect();return [t.clientX-r.left,t.clientY-r.top]};
 const ini=ts=>{if(!ts.length){g=null;return}const a=pt(ts[0]),b=ts.length>1?pt(ts[1]):null;g={n:b?2:1,a,m:b?[(a[0]+b[0])/2,(a[1]+b[1])/2]:a,d:b?Math.hypot(a[0]-b[0],a[1]-b[1]):0,k:zm.k,x:zm.x,y:zm.y,mv:false}};
 c.addEventListener("touchstart",e=>ini(e.touches),{passive:true});
 c.addEventListener("touchmove",e=>{if(!g)return;const ts=e.touches;if(ts.length>1){if(e.cancelable)e.preventDefault();if(g.n!==2){ini(ts);return}const a=pt(ts[0]),b=pt(ts[1]),m=[(a[0]+b[0])/2,(a[1]+b[1])/2];
    zm.k=Math.max(1,Math.min(7,g.k*Math.hypot(a[0]-b[0],a[1]-b[1])/Math.max(g.d,1)));zm.x=m[0]-(g.m[0]-g.x)*zm.k/g.k;zm.y=m[1]-(g.m[1]-g.y)*zm.k/g.k;g.mv=true;zAplica()}
  else if(zm.k>1){if(e.cancelable)e.preventDefault();const a=pt(ts[0]);if(!g.mv&&Math.hypot(a[0]-g.a[0],a[1]-g.a[1])<8)return;g.mv=true;zm.x=g.x+a[0]-g.a[0];zm.y=g.y+a[1]-g.a[1];zAplica()}},{passive:false});
 const fim=e=>{if(g&&g.mv)zm.fim=Date.now();ini(e.touches)};c.addEventListener("touchend",fim);c.addEventListener("touchcancel",fim);
 $("mzx").onclick=zVolta;addEventListener("resize",()=>{if(zm.k>1&&$("mz").clientWidth)zAplica()});
 /* se a página já estiver ampliada, deixa a pinça livre para poder diminuir */
 const livre=e=>(window.visualViewport&&visualViewport.scale>1.01)||(e.target.closest&&e.target.closest("#pin"));
 for(const t of ["gesturestart","gesturechange"])document.addEventListener(t,e=>{if(!livre(e))e.preventDefault()},{passive:false});
 document.addEventListener("touchmove",e=>{if(e.touches.length>1&&e.cancelable&&!livre(e))e.preventDefault()},{passive:false})}
/* tocar no nome (ou no número) no mapa abre a mensagem desse cliente */
$("mimg").addEventListener("click",e=>{if(!alvos||Date.now()-zm.fim<350)return;const r=e.currentTarget.getBoundingClientRect(),k=alvos.W/r.width,px=(e.clientX-r.left)*k,py=(e.clientY-r.top)*k;let best=null,bd=14*k;
 for(const a of alvos.l){const dx=Math.max(a.b.x-px,0,px-a.b.x-a.b.w),dy=Math.max(a.b.y-py,0,py-a.b.y-a.b.h),d=Math.hypot(dx,dy);if(d<bd){bd=d;best=a.j}}
 const i=best?S.jobs.indexOf(best):-1;if(i>=0)abrirMsg(i)});
function abrirMsg(i){aba("msg");const c=$("c"+i);if(!c)return;if(!c.classList.contains("open"))c.firstElementChild.click();c.scrollIntoView({block:"start"})}
async function mostrarMapa(){if(!S.jobs.length){$("ruas").hidden=true;$("mapv").hidden=false;$("mapv").textContent='Ainda não tem rota. Escolha os prints ou a gravação e toque em "Criar rota nova".';zVolta();$("mz").hidden=$("mimg").hidden=$("mtoque").hidden=$("bBaixa").hidden=$("mdica").hidden=true;return}
 $("mapv").hidden=false;$("mapv").textContent="Desenhando o mapa…";const cv=await desenhar();
 try{mapBlob=await new Promise((r,no)=>{try{cv.toBlob(r,"image/png")}catch(e){no(e)}})}catch(_){mapBlob=null}
 if(!mapBlob){$("mapv").textContent="Não consegui gerar a imagem do mapa (sem internet?).";return}
 const old=$("mimg").src;$("mimg").src=URL.createObjectURL(mapBlob);alvos={W:cv.width,l:cv.alvos};if(old.startsWith("blob:"))URL.revokeObjectURL(old);
 $("mz").hidden=$("mimg").hidden=$("mtoque").hidden=false;$("mapv").hidden=true;$("mdica").hidden=false;$("bBaixa").hidden=false;
 const m=document.createElement("canvas");m.width=view.MW;m.height=view.H;m.getContext("2d").drawImage(cv,0,0);m.toBlob(b=>{const o=$("pimg").src;$("pimg").src=URL.createObjectURL(b);if(o.startsWith("blob:"))URL.revokeObjectURL(o)},"image/jpeg",.85)}
$("bBaixa").onclick=async()=>{if(!mapBlob)return;const nome="Rota-"+dataBR(S.data||amanha()).arq+".png";const f=new File([mapBlob],nome,{type:"image/png"});
 try{if(navigator.canShare&&navigator.canShare({files:[f]})){await navigator.share({files:[f],title:nome});return}}catch(e){if(e&&e.name==="AbortError")return}
 const a=document.createElement("a");a.href=URL.createObjectURL(mapBlob);a.download=nome;document.body.append(a);a.click();a.remove()};

/* ---------- previsão do tempo (Open-Meteo) para o dia da rota ---------- */
const TEMPO=[[[0],"☀️"],[[1,2],"🌤️"],[[3],"☁️"],[[45,48],"🌫️"],[[51,53,55],"🌦️"],[[56,57,66,67],"🧊"],[[61,63,80,81],"🌧️"],[[65,82],"🌧️"],[[71,73,77,85],"🌨️"],[[75,86],"❄️"],[[95,96,99],"⛈️"]];
function hojeISO(){const d=new Date();return d.getFullYear()+"-"+String(d.getMonth()+1).padStart(2,"0")+"-"+String(d.getDate()).padStart(2,"0")}
let tempoCache={},tempoPed=0;
async function previsao(){const el=$("tempo"),ped=++tempoPed;const dia=S.data&&S.data>=hojeISO()?S.data:amanha();
 const pos=S.jobs.filter(temPos),lat=pos.length?pos.reduce((a,j)=>a+j.lat,0)/pos.length:40.76,lon=pos.length?pos.reduce((a,j)=>a+j.lon,0)/pos.length:-73.97;
 const k=dia+"|"+lat.toFixed(1)+"|"+lon.toFixed(1);let c=tempoCache[k];
 if(!c||Date.now()-c.t>18e5){try{const r=await fetch(`https://api.open-meteo.com/v1/forecast?latitude=${lat.toFixed(1)}&longitude=${lon.toFixed(1)}&daily=weather_code,temperature_2m_max,temperature_2m_min,precipitation_probability_max&timezone=America%2FNew_York&start_date=${dia}&end_date=${dia}`);if(!r.ok)throw 0;const d=(await r.json()).daily;if(!d||d.temperature_2m_max[0]==null)throw 0;c=tempoCache[k]={t:Date.now(),cod:d.weather_code[0],mx:d.temperature_2m_max[0],mn:d.temperature_2m_min[0],pc:d.precipitation_probability_max[0]}}catch(_){}}
 if(ped!==tempoPed)return;el.hidden=!c;if(!c)return;
 const dt=dataBR(dia),ic=(TEMPO.find(t=>t[0].includes(c.cod))||[0,"🌡️"])[1],neve=[56,57,66,67,71,73,75,77,85,86].includes(c.cod)||c.mx<=1,g=v=>Math.round(v)+0;
 el.innerHTML=`<b>${ic} ${g(c.mx)}° / ${g(c.mn)}°C</b>${esc(dt.dia[0].toUpperCase()+dt.dia.slice(1,3))}${c.pc!=null?` · ${neve?"Neve":"Chuva"} ${c.pc}%`:""}`}
document.addEventListener("visibilitychange",()=>{if(!document.hidden)previsao()});

/* ---------- ruas fechadas (dados abertos da prefeitura de NYC, atualizados todo dia) ---------- */
const NYC="https://data.cityofnewyork.us/resource/";
const rotaRua=j=>predio(j).split("|")[0].split(" ").slice(1).join(" ");
const bonito=t=>String(t||"").replace(/\s+/g," ").trim().toLowerCase().replace(/\b[a-z]/g,m=>m.toUpperCase()).replace(/\bStreet\b/g,"St").replace(/\bAvenue\b/g,"Ave").replace(/\bWest (?=\d)/g,"W ").replace(/\bEast (?=\d)/g,"E ");
function metros(p,a,b){const kx=Math.cos(p[1]*Math.PI/180)*111320,ky=110540,ax=(a[0]-p[0])*kx,ay=(a[1]-p[1])*ky,dx=(b[0]-a[0])*kx,dy=(b[1]-a[1])*ky,q=dx*dx+dy*dy,t=q?Math.max(0,Math.min(1,-(ax*dx+ay*dy)/q)):0;return Math.hypot(ax+t*dx,ay+t*dy)}
async function pega(ds,where,sel){const c=new AbortController(),t=setTimeout(()=>c.abort(),12000);try{const r=await fetch(NYC+ds+".json?$limit=5000&$select="+encodeURIComponent(sel)+"&$where="+encodeURIComponent(where),{signal:c.signal});if(!r.ok)throw new Error("ruas "+r.status);return await r.json()}finally{clearTimeout(t)}}
let RUAS={k:"",t:0,ok:null,m:new Map()};
const kr=j=>[j.nome,j.tipo,j.lat,j.lon,j.end].join("|");
const ruaDe=j=>RUAS.m.get(kr(j))||[];
async function ruas(){const l=S.jobs.filter(temPos),dia=S.data;const k=dia+"#"+l.map(kr).sort().join("#");if(!l.length||(k===RUAS.k&&RUAS.ok&&Date.now()-RUAS.t<18e5))return false;
 const novo={k,t:Date.now(),ok:true,m:new Map()};
 try{const [ob,ev]=await Promise.all([
   pega("i6b5-j7bu",`work_start_date<='${dia}T23:59:59' AND work_end_date>='${dia}T00:00:00' AND (${l.map(j=>`within_circle(the_geom,${(+j.lat).toFixed(6)},${(+j.lon).toFixed(6)},350)`).join(" OR ")})`,"the_geom,onstreetname,fromstreetname,tostreetname,work_end_date"),
   pega("tvpp-9vvx",`start_date_time<='${dia}T20:00:00' AND end_date_time>='${dia}T07:00:00' AND upper(street_closure_type) like '%STREET CLOSURE%'`,"event_name,event_borough,event_location,start_date_time,end_date_time")]);
  for(const j of l){const mr=rotaRua(j),ach=new Map();
   for(const o of ob){if(!o.the_geom)continue;let d=1e9;for(const li of o.the_geom.coordinates)for(let i=1;i<li.length;i++)d=Math.min(d,metros([j.lon,j.lat],li[i-1],li[i]));
    const mesma=mr&&tk(o.onstreetname).join(" ")===mr;const nivel=(mesma&&d<=60)||d<=(mr?20:30)?2:d<=80?1:0;if(!nivel)continue;
    const tr=`${bonito(o.onstreetname)}, entre ${bonito(o.fromstreetname)} e ${bonito(o.tostreetname)}`,fim=String(o.work_end_date).slice(0,10),a=ach.get(tr);if(!a||fim>a.fim||nivel>a.nivel)ach.set(tr,{nivel:Math.max(nivel,a?a.nivel:0),fim:a&&a.fim>fim?a.fim:fim})}
   const res=[...ach].sort((a,b)=>b[1].nivel-a[1].nivel).map(([tr,a])=>`${a.nivel===2?"obra na rua":"obra perto"}: ${tr} (até ${a.fim.slice(8,10)}/${a.fim.slice(5,7)})`);
   const cid=(j.end.match(/brooklyn|queens|bronx|staten island|long island city/i)||["manhattan"])[0].toLowerCase().replace("long island city","queens");
   if(mr)for(const e of ev){if(!String(e.event_borough).toLowerCase().includes(cid))continue;for(const m of String(e.event_location).replace(/^[^:]*:\s*/,"").matchAll(/([^,]+?)\s+between\s+([^,]+?)\s+and\s+([^,]+)/gi)){if(tk(m[1]).join(" ")!==mr)continue;const x=`evento na rua: ${bonito(m[1])}, entre ${bonito(m[2])} e ${bonito(m[3])} (confira se é o seu trecho)`;if(!res.includes(x))res.push(x)}}
   if(res.length)novo.m.set(kr(j),res)}}
 catch(e){console.warn(e);novo.ok=false}
 if(k!==S.data+"#"+S.jobs.filter(temPos).map(kr).sort().join("#"))return false;RUAS=novo;
 const d=new Date(),h=String(d.getHours()).padStart(2,"0")+":"+String(d.getMinutes()).padStart(2,"0");$("ruas").hidden=false;$("ruas").textContent=novo.ok?`Ruas checadas às ${h} nos dados da prefeitura (licenças de obra e eventos): ${novo.m.size?novo.m.size+(novo.m.size>1?" paradas com aviso":" parada com aviso"):"nenhum aviso"}. Acidentes e bloqueios de última hora não aparecem aqui.`:"Não consegui checar as ruas fechadas agora. Abra o app de novo para tentar.";return true}
const VR="#b45309";

/* ---------- mensagens ---------- */
const TM=[10,15,20,30,45,60];
const ios=/iPhone|iPad|iPod|Macintosh/.test(navigator.userAgent);
const fmt=t=>t.replace(/(\d{3})(\d{3})(\d{4})/,"$1-$2-$3");
/* frase de fim de ano pela data da rota: 1–25/dez Happy Holidays, 26–31/dez Ano Novo */
function festas(){const [y,mo,d]=(S.data||amanha()).split("-").map(Number);if(mo!==12)return "";return d<=25?"Happy Holidays and a wonderful New Year! ✨\n\n":`Happy New Year! Wishing you a wonderful ${y+1}! ✨\n\n`}
/* no "Other" a mensagem diz o que vamos buscar: "pickup of the bin and blankets" */
const coisas=s=>s.extra?"pickup of the "+[+s.bins>0?(+s.bins===1?"bin":"bins"):"",s.extra.replace(/^\d+ /,"")].filter(Boolean).join(" and "):"pickup of the bins";
const msg=(s,m)=>`Hello, this is Piece of Cake Bin/Box Service. We are on the way. Please make sure there is a clear path for the ${s.tipo==="D"?"delivery of your supplies":coisas(s)}. Thank you for choosing Piece of Cake Moving & Storage.
${s.tipo==="P"&&(!s.extra||+s.bins>0)?"\nKindly make sure the "+(s.extra&&+s.bins===1?"bin is":"bins are")+" completely empty, with no paper or trash inside. We really appreciate it!\n":""}
Please confirm your address:
${s.end}
${faltaApto(s)?"Apt number?\n\n":""}ETA: ${m} minutes

Tips are much appreciated.

${festas()}Thanks!`;
function link(nums,txt){const b=encodeURIComponent(txt),ns=nums.map(t=>"+1"+t);if(ns.length===1)return "sms:"+ns[0]+(ios?"&":"?")+"body="+b;return ios?"sms:/open?addresses="+ns.join(",")+"&body="+b:"sms:"+ns.join(",")+"?body="+b}
let escolha=[];
const rotulo=(s,j)=>contatos(s)[j][0]+(j>=(s.tels||[]).length&&contatos(s)[j][0]!=="Contato reserva"?" (reserva)":"");
function enviados(){try{return JSON.parse(localStorage.getItem("rota-env")||"[]")}catch(_){return []}}
function marcar(k){const e=enviados();if(!e.includes(k)){e.push(k);try{localStorage.setItem("rota-env",JSON.stringify(e.slice(-200)))}catch(_){}}}
function mensagens(){const cl=$("cl");if(!S.jobs.length){cl.innerHTML='<div class="vazio">Sem clientes ainda.</div>';return}
 const env=enviados();escolha=S.jobs.map(j=>contatos(j).map((_,k)=>k<(j.tels||[]).length));let h="",last="";
 S.jobs.forEach((s,i)=>{const k=s.tipo==="D"?D:P;if(s.tipo!==last){last=s.tipo;h+=`<div class="sec" style="color:${k}">${s.tipo==="D"?"Entregas":"Coletas"}</div>`}
  const nums=(s.tels||[]).map(([r,t])=>`${esc(r)}: ${fmt(t)}`).join(" · ");
  h+=`<div class="c${env.includes(marca(s))?" feito":""}" id="c${i}" style="--k:${k}"><button aria-expanded="false" data-i="${i}"><div class="n">${i+1}. ${esc(s.nome)}</div><div class="i">${s.tipo==="D"?"Entrega":"Coleta"} · ${esc(qtd(s))} · ${esc(horaCurta(s.hora))}</div><div class="i">${esc(s.end)}</div><div class="i">${nums||"sem telefone"}</div>${(s.reserva||[]).map(([r,t])=>`<div class="i">Reserva · ${esc(r)}: ${fmt(t)}</div>`).join("")}${juntoCom(i)?`<div class="jt">Mesmo prédio: fazer junto com ${esc(juntoCom(i))}</div>`:""}${ruaDe(s).length?`<div class="jt rf">Rua pode estar fechada · ${ruaDe(s).map(esc).join("<br>")}</div>`:""}${s.aviso?`<div class="i" style="font-weight:700;margin-top:4px">⚠ ${esc(s.aviso)}</div>`:""}</button>
  <div class="eta">${contatos(s).length>1?`<p>Mandar para:</p><div class="para">${contatos(s).map(([r],j)=>{const on=escolha[i][j];return `<button data-c="${i}" data-j="${j}" aria-pressed="${on}">${on?"✓ ":""}${esc(rotulo(s,j))}</button>`}).join("")}</div>`:""}${(s.reserva||[]).length?`<p>Se o cliente não atender:</p><div class="para">${s.reserva.map(([r,t])=>`<a class="lig" href="tel:+1${esc(t)}">Ligar para ${esc(r)}</a>`).join("")}</div>`:""}<p>ETA — chego em:</p><div class="g" id="g${i}"></div><p class="ok" id="ok${i}" hidden></p></div></div>`});
 cl.innerHTML=h;S.jobs.forEach((s,i)=>gEta(i))}
function gEta(i){const s=S.jobs[i],nums=contatos(s).filter((_,j)=>escolha[i][j]).map(x=>x[1]);$("g"+i).innerHTML=nums.length?TM.map(m=>`<a href="${esc(link(nums,msg(s,m)))}" data-s="${i}" data-m="${m}">${m} min</a>`).join(""):`<p style="grid-column:1/-1">Escolha pelo menos um número.</p>`}
$("cl").addEventListener("click",e=>{const cl=$("cl");const a=e.target.closest("a[data-s]");
 if(a){const i=+a.dataset.s,s=S.jobs[i],ok=$("ok"+i);const quem=contatos(s).filter((_,j)=>escolha[i][j]).map(x=>fmt(x[1])).join(" e ");ok.hidden=false;ok.textContent="Abrindo o Mensagens para "+quem+"…";marcar(marca(s));$("c"+i).classList.add("feito");return}
 const p=e.target.closest("button[data-c]");if(p){const i=+p.dataset.c,j=+p.dataset.j;escolha[i][j]=!escolha[i][j];p.setAttribute("aria-pressed",escolha[i][j]);p.textContent=(escolha[i][j]?"✓ ":"")+rotulo(S.jobs[i],j);gEta(i);return}
 const b=e.target.closest("button[data-i]");if(!b)return;const c=b.parentElement,open=!c.classList.contains("open");for(const o of cl.querySelectorAll(".c.open")){o.classList.remove("open");o.firstElementChild.setAttribute("aria-expanded","false")}if(open){c.classList.add("open");b.setAttribute("aria-expanded","true")}});

/* ---------- editar ---------- */
function editar(){const el=$("el");if(!S.jobs.length){el.innerHTML='<div class="vazio">Sem clientes ainda.</div>';return}
 el.innerHTML=S.jobs.map((j,i)=>{const k=j.tipo==="D"?D:P;return `<div class="ej" style="--k:${k}" data-i="${i}">
 <div class="top"><span class="num">${i+1}</span><b>${esc(j.nome)}</b><button class="mini" data-a="up" aria-label="Subir">↑</button><button class="mini" data-a="down" aria-label="Descer">↓</button></div>
 ${juntoCom(i)?`<div class="jt">Mesmo prédio: fazer junto com ${esc(juntoCom(i))}</div>`:""}<label class="f">Nome</label><input type="text" data-f="nome" value="${esc(j.nome)}">
 <div class="two"><div><label class="f">Tipo</label><select data-f="tipo"><option value="D"${j.tipo==="D"?" selected":""}>Entrega</option><option value="P"${j.tipo==="P"?" selected":""}>Coleta</option></select></div><div><label class="f">Hora</label><input type="text" data-f="hora" value="${esc(j.hora)}"></div></div>
 <div class="two"><div><label class="f">Bins</label><input type="number" inputmode="numeric" data-f="bins" value="${+j.bins||0}"></div><div><label class="f">Caixas (ex. M:30, L:5)</label><input type="text" data-f="caixas" value="${esc(caixasTxt(j.caixas))}"></div></div>
 <label class="f">Telefones (separe com vírgula)</label><input type="text" inputmode="tel" data-f="tels" value="${esc((j.tels||[]).map(t=>t[1]).join(", "))}">
 <label class="f">Contato reserva (ex. Ana 212-555-0100)</label><input type="text" data-f="reserva" value="${esc((j.reserva||[]).map(([r,n])=>r+" "+fmt(n)).join(", "))}">
 <label class="f">Endereço</label><input type="text" data-f="end" value="${esc(j.end)}">${campoApto(j,i)}
 <label class="f">Aviso</label><input type="text" data-f="aviso" value="${esc(j.aviso)}">
 <div class="row" style="margin-top:10px"><button class="btn sec" data-a="pin">${temPos(j)?"Ajustar no mapa":"Marcar no mapa"}</button><button class="btn sec" data-a="del" style="color:${P}">Excluir</button></div></div>`}).join("")}
let delPend=-1;
$("el").addEventListener("change",async e=>{const f=e.target.dataset.f;if(!f)return;const i=+e.target.closest(".ej").dataset.i,j=S.jobs[i],v=e.target.value;
 if(f==="bins")j.bins=Math.max(0,parseInt(v)||0);
 else if(f==="caixas"){const c=/[:=]/.test(v)?{}:acharCaixas(v,true,true).cx;if(!Object.keys(c).length)for(const m of v.matchAll(/([A-Za-z]+)\s*[:=]?\s*(\d+)/g)){const k=CX.find(x=>x.toLowerCase()===m[1].toLowerCase())||m[1].toUpperCase();c[k]=+m[2]}j.caixas=c}
 else if(f==="tels"){const ns=v.split(/[,;]+/).map(t=>t.replace(/\D/g,"").slice(-10)).filter(t=>t.length===10);j.tels=ns.map((n,k)=>[(j.tels||[]).find(t=>t[1]===n)?.[0]||(ns.length>1?"Número "+(k+1):j.nome.split(" ")[0]),n])}
 else if(f==="reserva")j.reserva=v.split(/[,;]+/).map(t=>[t.replace(/[^A-Za-zÀ-ÿ' ]/g," ").replace(/\s+/g," ").trim()||"Contato reserva",t.replace(/\D/g,"").slice(-10)]).filter(t=>t[1].length===10);
 else if(f==="end"){j.end=v.trim();status("Achando o endereço no mapa…");const p=await geo(j.end);if(p){j.lat=p.lat;j.lon=p.lon;j.pinManual=false;status("Endereço achado.")}else status("Não achei esse endereço. Use \"Marcar no mapa\".")}
 else j[f]=v.trim();salvar();if(f==="nome"||f==="tipo"||f==="end")editar();tudo(false)});
$("el").addEventListener("click",e=>{const b=e.target.closest("button[data-a]");if(!b)return;const i=+b.closest(".ej").dataset.i,a=b.dataset.a;
 if(a==="up"&&i>0){[S.jobs[i-1],S.jobs[i]]=[S.jobs[i],S.jobs[i-1]]}else if(a==="down"&&i<S.jobs.length-1){[S.jobs[i+1],S.jobs[i]]=[S.jobs[i],S.jobs[i+1]]}
 else if(a==="del"){if(delPend!==i){delPend=i;b.textContent="Toque de novo para excluir";return}S.jobs.splice(i,1);delPend=-1}
 else if(a==="pin"){abrirPin(i);return}else return;salvar();editar();tudo(false)});
let limpaT=0;
$("bLimpa").onclick=()=>{const b=$("bLimpa");if(!limpaT){b.textContent="Toque de novo para apagar tudo";limpaT=setTimeout(()=>{limpaT=0;b.textContent="Limpar tudo"},5000);return}
 clearTimeout(limpaT);limpaT=0;b.textContent="Limpar tudo";try{localStorage.removeItem("rota-atual");localStorage.removeItem("rota-env")}catch(_){}
 S={data:amanha(),jobs:[]};files=[];$("fl").value="";$("flt").textContent="";$("dt").value=S.data;mapBlob=null;view=null;setBusy(false);tudo();aba("mapa");mostrarHist();status("Rota atual apagada. Os mapas anteriores continuam guardados.")};
$("bOrdem").onclick=()=>{ordenar();salvar();editar();tudo(false);status("Ordem refeita: entregas da manhã primeiro, depois as coletas.")};
$("bNovo").onclick=()=>{S.jobs.push({num:"",nome:"Novo cliente",tipo:"D",hora:"8:00 AM",tels:[],end:"",bins:0,caixas:{},aviso:"",lat:null,lon:null});salvar();editar();tudo(false);$("el").lastElementChild.scrollIntoView({behavior:"smooth"})};
let pinI=-1;
function abrirPin(i){if(!view){status("Crie a rota primeiro.");return}pinI=i;$("pint").textContent=`Toque no lugar certo de ${S.jobs[i].nome} no mapa. Arraste para ver mais.`;$("pin").hidden=false}
$("pinx").onclick=()=>{$("pin").hidden=true};
$("pimg").addEventListener("click",e=>{const r=e.currentTarget.getBoundingClientRect();const px=(e.clientX-r.left)/r.width*view.MW,py=(e.clientY-r.top)/r.height*view.H;const [lat,lon]=demerc(view.sx+px/view.s,view.sy+py/view.s);const j=S.jobs[pinI];j.lat=lat;j.lon=lon;j.pinManual=true;$("pin").hidden=true;salvar();editar();tudo(false);status(`${j.nome}: posição ajustada.`)});

/* ---------- abas e início ---------- */
function aba(n){for(const t of ["mapa","msg","ed"]){$(t).hidden=t!==n;$("tb-"+t).setAttribute("aria-selected",t===n)}}
$("tb-mapa").onclick=()=>aba("mapa");$("tb-msg").onclick=()=>aba("msg");$("tb-ed").onclick=()=>aba("ed");
async function tudo(ed=true){previsao();mensagens();if(ed)editar();if(await ruas()&&!document.querySelector("#cl .c.open"))mensagens();await mostrarMapa()}
$("dt").onchange=()=>{const old=S.data;if(!$("dt").value){$("dt").value=old;return}dataEscolhida=true;S.data=$("dt").value;try{localStorage.setItem("rota-hist",JSON.stringify(hist().filter(r=>r.data!==old)))}catch(_){}salvar();tudo(false)};
$("fl").onchange=()=>{files=[...$("fl").files];mostraEscolha()};
function mostraEscolha(){const ev=f=>f.type.startsWith("video")||/\.(mov|mp4|m4v)$/i.test(f.name);const v=files.filter(ev).length,im=files.length-v;$("flt").textContent=files.length?[im?im+" print"+(im>1?"s":""):"",v?v+" gravação":""].filter(Boolean).join(" + ")+" escolhido"+(files.length>1?"s":""):"";setBusy(false)}
$("bNova").onclick=()=>ler(true);$("bAdd").onclick=()=>ler(false);$("bPara").onclick=()=>{parar=true;status("Parando…")};
window.__rota={lerCartoes,juntar,get S(){return S},get view(){return view}};
carregar();if(!S.data)S.data=amanha();$("dt").value=S.data;tudo();guardarHist();mostrarHist();
/* ---------- versão nova: o Safari guarda a página antiga por alguns minutos; aqui o app confere e recarrega sozinho ---------- */
const VER=(document.querySelector('script[src^="app.js"]')?.src.match(/v=(\w+)/)||[])[1]||"";
{const v=document.createElement("small");v.style.opacity=".7";v.textContent=" · versão "+VER;document.querySelector("header p").append(v)}
async function atualizarApp(){if(!VER||!navigator.onLine)return;try{const t=await (await fetch("./",{cache:"reload"})).text();const n=(t.match(/app\.js\?v=(\w+)/)||[])[1];
 if(!n||n===VER||files.length||!$("bPara").hidden||document.querySelector("#cl .c.open")||sessionStorage.getItem("rota-ver")===n)return;sessionStorage.setItem("rota-ver",n);location.replace("./?v="+n)}catch(_){}}
atualizarApp();document.addEventListener("visibilitychange",()=>{if(!document.hidden)atualizarApp()});
}
