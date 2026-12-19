'use strict'
const assert=require('node:assert/strict')
const gcd=(a,b)=>b===0n?a:gcd(b,a%b)
const W=[8,11,16,13,16,11,8,13]
const num=[12,5,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,26,51,2,3,4,5,6,7,8,9,10,11,12,13,2]
const gs=num.slice(1).map((b,i)=>num[i]===51?47:num[i]===13&&b===2?7:1)
const d0=1232852370134412010843917682786795782151n
const radical=2n*3n*5n*7n*11n*13n*17n*47n
const modulus=gs.reduce((m,g,i)=>m*BigInt(num[i]*g),radical)
function check(d){
 assert(2n*d>3n*BigInt(num[0]) && gcd(d,BigInt(num[0]))===1n && d%2n===1n)
 let M=modulus, a=BigInt(num[0]), E=0
 for(let i=0;i<gs.length;i++){
  d%=M
  assert(M%(2n*a)===0n)
  let q=(d+a-1n)/a
  if(q%2n===0n)q++
  const r=a*q-d
  assert(r>0n && r<2n*a && M%(a*r)===0n)
  const g=gcd(d*q,r),b=r/g
  assert.equal(g,BigInt(gs[i]))
  assert.equal(b,BigInt(num[i+1]))
  if(g!==1n || !W.some((x,j)=>x===Number(a)&&W[(j+1)%8]===Number(b)))E++
  M/=a*g
  d=d*q/g
  a=b
 }
 const H=num.filter(x=>x>=16).length,L=num.length
 assert.equal(6*(L-4*H)+E,134)
 assert.equal(M,radical)
 return {L,H,E}
}
console.log(String(d0),String(modulus),check(d0))
assert.deepEqual(check(d0+modulus),check(d0))

// Check all starts at one prime for each of the two other tight paths.
// Every test is necessary. Only the p-part of each division loses digits.
function inverse(a,m){
 let b=m,u=1n,v=0n
 while(b){
  const t=a/b
  ;[a,b]=[b,a%b]
  ;[u,v]=[v,u-t*v]
 }
 assert.equal(a,1n)
 return (u%m+m)%m
}
function part(a,p){
 let P=1n
 while(a%p===0n){P*=p;a/=p}
 return P
}
function exclude(prefix,p){
 const word=prefix.concat(num.slice(3))
 const m=gs.reduce((M,g,i)=>M*part(BigInt(word[i]*g),p),p)
 let M=m
 const steps=gs.map((g,i)=>{
  const a=BigInt(word[i]),b=BigInt(word[i+1]),r=BigInt(g)*b
  const P=part(a*BigInt(g),p),A=part(a,p)
  M/=P
  return {b,r,P,A,m:M,unit:inverse(a*BigInt(g)/P,M)}
 })
 assert.equal(M,p)
 let far=0
 starts:for(let x=0n;x<m;x++){
  if(BigInt(word[0])%p===0n && x%p===0n)continue
  let d=x,n=0
  for(const {b,r,P,A,m,unit} of steps){
   const D=d*(d+r)
   if((d+r)%A || D%P)continue starts
   d=D/P*unit%m
   if(b%p===0n && d%p===0n)continue starts
   far=Math.max(far,++n)
  }
  assert.fail('unexpected surviving start '+String(x))
 }
 console.log({prefix,p,m,far})
}
exclude([10,9,2],5n)
exclude([10,9,14],13n)

// Exhaust local starts. At 2, two odd arguments gain a digit
// in the difference numerator when the raw numerator is even.
function local(p){
 const digits=(x)=>{let v=0;while(x%p===0){x/=p;v++}return v}
 let loss=0,h=1
 for(let i=0;i<gs.length;i++){
  const a=num[i],b=num[i+1],g=gs[i]
  h=Math.max(h,loss+digits(a*g)+1)
  loss+=digits(a*g)-(p===2&&b%2===0?1:0)
 }
 const m=p**h
 let m0=m
 const ops=gs.map((g,i)=>{
  const a=num[i],b=num[i+1],v=p**digits(a*g),u=p**digits(a)
  m0=m0/v*(p===2&&b%2===0?2:1)
  const inv=Number(inverse(BigInt(a*g/v),BigInt(m0)))
  return {b,r:g*b,v,u,M:m0,inv}
 })
 let count=0,ok=new Uint8Array(m)
 starts:for(let x=0;x<m;x++){
  if(num[0]%p===0&&x%p===0)continue
  let d=x
  for(let {b,r,v,u,M,inv} of ops){
   if((d+r)%u || p===2&&(d+r)%(2*u)!==u)continue starts
   let t=d*(d+r)
   if(t%v)continue starts
   if(!Number.isSafeInteger(t)||!Number.isSafeInteger(M*M))throw Error("unsafe arithmetic")
   d=(t/v%M)*inv%M
   if((p===2||b%p===0)&&d%p===0)continue starts
  }
  count++;ok[x]=1
 }
 // Reduce the periodic mask only after testing every residue.
 let mod=m
 while(mod%p===0){
  let k=mod/p,match=true
  for(let j=k;j<mod;j++)if(ok[j]!==ok[j%k]){match=false;break}
  if(!match)break
  mod=k
 }
 const residues=[]
 for(let i=0;i<mod;i++)if(ok[i])residues.push(i)
 return {p,h,m,count,mod,residues}
}
const table=[2,3,5,7,11,13,17,47].map(local)
console.log(table.map(({p,h,m,count,mod,residues})=>[p,h,m,count,mod,residues.length]))
let total=table.reduce((x,r)=>x*BigInt(r.count),1n),period=table.reduce((x,r)=>x*BigInt(r.m),1n),f=gcd(total,period)
console.log(String(total),String(period),String(total/f),String(period/f))

// First combine five small masks, then filter with all the others.
let step=1n,starts=[0n]
for(const prime of [2,3,5,13,17]){
 const {mod,residues}=table.find(({p})=>p===prime)
 const m=BigInt(mod),u=inverse(step,m)
 starts=starts.flatMap(x=>residues.map(y=>x+step*((((BigInt(y)-x)*u)%m+m)%m)))
 step*=m
}
assert.equal(starts.length,4096)
const successful=starts.filter(x=>x>18n&&table.every(({mod,residues})=>residues.includes(Number(x%BigInt(mod))))).sort((x,y)=>x<y?-1:x>y?1:0)
console.log({step,successes:successful.length,least:successful[0]})
assert.equal(successful[0],3217423591n)
for(const x of successful)assert.deepEqual(check(x),{L:33,H:4,E:32})
let numClasses=table.reduce((x,r)=>x*BigInt(r.residues.length),1n)
let Q=table.reduce((x,r)=>x*BigInt(r.mod),1n)
assert.equal(total*Q,period*numClasses)
assert.equal(numClasses,41451520n)
assert.equal(Q,278668426961925000n)
console.log({numClasses,Q})
