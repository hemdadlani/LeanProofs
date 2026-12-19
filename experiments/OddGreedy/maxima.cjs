'use strict'
const assert=require('node:assert/strict')
const gcd=(a,b)=>b?gcd(b,a%b):a
function check(N){
 const Ms=[32,54,14,22,26,250]
 const G=Array.from({length:N+1},()=>[])
 for(let a=2;a<=N;a++)for(let r=1;r<2*a;r++)for(let g=1;g<=r;g+=2){
  if(r%g||gcd(r,a)!=1||(r+a)%2===0||r/g<2||r/g>N)continue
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
 let counts=[],best=[],n=0
 function visit(a,S,path){
  if(path.length>n){n=path.length;best=[]}
  if(path.length===n)best.push(path)
  counts[path.length]=(counts[path.length]||0)+1
  outer:for(let [b,g,T] of G[a]){
   let s=[]
   for(let j=0;j<T.length;j++){
    let v=0n
    for(let [x,y] of T[j])if(S[j]&x)v|=y
    if(!v)continue outer
    s.push(v)
   }
   visit(b,s,[...path,[b,g]])
  }
 }
 for(let i=2;i<=N;i++)visit(i,Ms.map(()=>-1n),[[i,1]])
 console.log(N,n,best.length); if(N===15)console.log(counts.slice(1))
 return best
}

// Every maximum has a direct arithmetic witness. In the two longest cases
// also compute the following reduced numerator using full integer division.
const witnesses=[[2,5],[2,7],[2,7],[2,11],[5,53],[5,53],[5,53],
 [5,563],[5,563],[4,877],[12,271],[13,834997],[12,9271],[12,9271]]
const lengths=[1,2,3,5,6,8,8,12,12,13,13,16,17,17]
function direct(a,d,L){
 assert(3*a<2*d&&gcd(a,d)===1&&d%2===1)
 let u=BigInt(a),v=BigInt(d),out=[[a,1]]
 for(let j=1;j<L;j++){
  let q=(v+u-1n)/u
  if(q%2n===0n)q++
  let r=u*q-v
  v*=q
  let g=gcd(r,v)
  u=r/g;v/=g
  out.push([Number(u),Number(g)])
 }
 return out
}
for(let n=2;n<=15;n++){
 let best=check(n),L=lengths[n-2]
 assert.equal(best[0].length,L)
 const w=direct(...witnesses[n-2],L)
 assert(w.every(([a])=>a>=2&&a<=n))
 assert(best.some(p=>JSON.stringify(p)===JSON.stringify(w)))
 if(n===15){
  let W=[[10,495821],[12,9271]].map(([a,d])=>{
    let t=direct(a,d,18)
    assert.equal(t.pop()[0],1)
    return t
  })
  assert.deepEqual(best,W)
  console.log(W.map(t=>t.map(([a])=>a)))
 }
}

