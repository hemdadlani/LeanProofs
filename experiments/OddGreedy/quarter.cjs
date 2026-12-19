'use strict'

const gcd=(a,b)=>b?gcd(b,a%b):a
const assert=require('node:assert/strict')
const W=[8,11,16,13,16,11,8,13]
function certificate({scale,bonus}){
 function weight(a,b,g){
  const edge=g===1 && W.includes(a) && W.includes(b)
  return (b<16?scale:-3*scale)+(edge?0:bonus)
 }
 const Ms=[32,54,50,98,22,26,34,38,46,58]
 const G=[],seen=[]
 function outgoing(a){
 if(G[a])return G[a]
 if(a>200)throw a
 G[a]=[]
 for(let r=1;r<2*a;r++)for(let g=1;g<=r;g+=2){
  if(r%g||gcd(r,a)!=1||(r+a)%2===0||r/g<2)continue
  let b=r/g
  let T=Ms.map(m=>{
   let map=new Map()
   for(let d=(a-r+2*a)%(2*a);d<m*a*g;d+=2*a){
    let e=d*((d+r)/a)
    if(e%g||gcd(e/g,gcd(m,b))!==1)continue
    let x=d%m,y=(e/g)%m
    map.set(x,(map.get(x)||0n)|(1n<<BigInt(y)))
   }
   return [...map].map(([x,v])=>[1n<<BigInt(x),v])
  })
  G[a].push([b,g,T])
 }
 return G[a]}
 let total=0,max=0,large=0,lim=0
 function visit(a,S,path,score){
  if(++total>300000||path.length>150)throw [total,path,score]
  max=Math.max(max,score)
  if(score<=0)return
  let L=seen[a]??=[]
  if(L.some(([t,R])=>t>=score&&S.every((z,i)=>(R[i]&z)===z)))return
  L.push([score,S])
  if(a>=16)large=Math.max(large,score)
  lim=Math.max(lim,a)
  outer:for(let [b,g,T] of outgoing(a)){
   let nextScore=score+weight(a,b,g)
   if(nextScore<=0)continue
   let s=[]
   for(let j=0;j<T.length;j++){
    let v=0n
    for(let [x,y] of T[j])if(S[j]&x)v|=y
    if(!v)continue outer
    s.push(v)
   }
   visit(b,s,[...path,b],nextScore)
  }
 }
 for(let i=2;i<=15;i++)visit(i,Ms.map(()=>-1n),[i],scale+bonus)
 const count=seen.flat().length
 console.log({total,count,max,large,lim})
 return {Ms,seen}

}

// Check an inductive cover without relying on the generating traversal.
// At a step with label (a,b,g), q runs through odd classes modulo m*g.
// d=aq-gb and e=dq/g. Negative representatives are allowed.
function verify({Ms,seen},{scale,bonus,limit,largest}){
 const rem=(x,m)=>(x%m+m)%m
 const bits=Ms.map(m=>Array.from({length:m},(_,i)=>1n<<BigInt(i)))
 const full=Ms.map(m=>(1n<<BigInt(m))-1n)
 const inside=(a,s,S)=>seen[a]?.find(([h,T])=>h>=s&&S.every((v,i)=>(v&T[i])===v))
 // Store only edges on which the selected covering score is exact.
 const starts=new Set(),incoming=new Map(),arcs=[]
 for(let a=2;a<=15;a++){
  const box=inside(a,scale+bonus,full)
  assert(box)
  if(box[0]===scale+bonus)starts.add(box)
 }
 let checks=0,nonempty=0
 for(let a=2;a<seen.length;a++)if(seen[a]){
  assert(a<=largest)
  for(let source of seen[a]){
   const [s,S]=source
   assert(1<=s&&s<=limit&&S.length===Ms.length)
   if(bonus===0 && s===17)assert.equal(a,2)
   for(let b=2;b<2*a;b++){
    if((a+b)%2===0||gcd(a,b)!==1)continue
    let base=s+scale*(b<16?1:-3)
    if(base+bonus<=0)continue
    const pair=W.some((x,i)=>x===a && W[(i+1)%8]===b)
    next:for(let g=1;g*b<2*a;g+=2){
     if(gcd(g,a)!==1)continue
     const t=base+(g===1 && pair?0:bonus)
     if(t<=0)continue
     checks++
     let T=[]
     for(let i=0;i<Ms.length;i++){
      const m=Ms[i],p=gcd(m,b),bit=bits[i]
      let mask=0n
      for(let q=1;q<m*g;q+=2){
       const d=a*q-g*b
       if(!(S[i]&bit[rem(d,m)])||d*q%g!==0)continue
       const e=rem(d*q/g,m)
       if(gcd(e,p)===1)mask|=bit[e]
      }
      if(!mask)continue next
      T.push(mask)
     }
     nonempty++
     const target=inside(b,t,T)
     assert(target)
     if(bonus)arcs.push([source,target])
     if(bonus && target[0]===t){
      if(!incoming.has(target))incoming.set(target,[])
      incoming.get(target).push({source,a,g})
     }
    }
   }
  }
 }
 console.log({checks,nonempty})
 if(bonus){
  // A box with score >18 has every nonunit continuation covered by an arc.
  // Keep all lower-scoring boxes conservatively, even if they are dead ends.
  const all=seen.flat(), low=all.filter(([s])=>s<=18)
  let live=new Set(all)
  const rows=[]
  for(let k=0;k<=4;k++){
   let max=0
   for(const [s] of live)max=Math.max(max,s)
   rows.push([live.size,max])
   const next=new Set(low)
   for(const [source,target] of arcs)if(live.has(target))next.add(source)
   live=next
  }
  console.log('Extension checks:',rows)
  assert.deepEqual(rows,[[72218,135],[52013,128],[47325,121],[45473,114],[44931,112]])
  const paths=[],stack=new Set()
  function trace(box,b,tail){
   assert(!stack.has(box),'cycle in equality search')
   stack.add(box)
   if(starts.has(box))paths.push(JSON.stringify([[b,1],...tail]))
   for(const {source,a,g} of incoming.get(box)||[])trace(source,a,[[b,g],...tail])
   stack.delete(box)
  }
  for(let a=2;a<seen.length;a++)
   for(const box of seen[a]||[])if(box[0]===limit)trace(box,a,[])
  const expected=[[10,9,2],[10,9,14],[12,5,2]].map(prefix=>{
   const word=prefix.concat([3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,26,51,2,3,4,5,6,7,8,9,10,11,12,13,2])
   return JSON.stringify(word.map((b,i)=>[b,i===20?47:i===32?7:1]))
  })
  assert.deepEqual(paths.sort(),expected.sort())
  console.log('Tight paths to maximum:',paths.length)
  // The other two suffixes fail the prime-power checks in stabilityWitness.cjs.
  excludeZero(Ms,seen,JSON.parse(expected.find(w=>w.startsWith('[[12,'))),largest)
 }
}

// Can a prefix of total score zero occur before the attaining word?
// Pull the required residue sets back through the word and two earlier steps.
function excludeZero(Ms,seen,word,largest){
 function pre(a,b,g,T){
  const S=[]
  for(let i=0;i<Ms.length;i++){
   const m=Ms[i],p=gcd(m,b)
   let s=0n
   for(let q=3;q<=m*g+1;q+=2){
    const d=a*q-b*g
    if(d*q%g)continue
    const e=d*q/g
    if(gcd(e,p)===1 && (T[i]&(1n<<BigInt(e%m))))s|=1n<<BigInt(d%m)
   }
   if(!s)return null
   S.push(s)
  }
  return S
 }
 assert.equal(word[0][0],12)
 let U=Ms.map(()=>-1n)
 for(let i=word.length-1;i>0;i--){
  U=pre(word[i-1][0],...word[i],U)
  assert(U)
 }
 const high=[]
 for(let b=17;b<2*largest;b+=2)if(gcd(b,12)===1){
  for(let h=1;h*12<2*b;h+=2)if(gcd(b,h)===1){
   const V=pre(b,12,h,U)
   if(V)(high[b]??=[]).push(V)
  }
 }
 let survivors=0
 for(let a=2;a<=largest;a+=2){
  const boxes=(seen[a]||[]).filter(([s])=>s===17)
  if(!boxes.length)continue
  for(let b=17;b<2*a;b+=2)if(high[b] && gcd(a,b)===1){
   for(let g=1;g*b<2*a;g+=2)if(gcd(g,a)===1)for(const V of high[b]){
    const T=pre(a,b,g,V)
    if(!T)continue
    for(const [,S] of boxes)if(T.every((v,i)=>(S[i]&v)!==0n))survivors++
   }
  }
 }
 console.log({predecessorLabels:high.flat().length,survivors})
 assert.equal(survivors,0)
}
for (const config of [
 {scale:1,bonus:0,limit:17,largest:101},
 {scale:6,bonus:1,limit:135,largest:194}
]){
 console.log(config)
 verify(certificate(config),config)
}

