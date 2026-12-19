'use strict'
const assert=require('node:assert/strict')
const w=[8,11,16,13,16,11,8,13]
const gcd=(x,y)=>y?gcd(y,x%y):x
// Test the local denominator recurrence with extra digits at 2.
// Choose each quotient modulo the remaining precision by exact division.
function accepts(x,p,t){
 let m=p===2?2**(14*t+1):p**(2*t)
 for(let i=0;i<8*t;i++){
  let a=w[i%8],b=w[(i+1)%8],y=x+b
  if(a%p===0&&x%p===0)return false
  while(a%p===0){
   if(y%p!==0)return false
   y/=p;a/=p;m/=p
  }
  if(p===2&&y%2===0)return false
  while(y%a)y+=m
  let q=y/a
  if(!Number.isSafeInteger(x*q))x=Number(BigInt(x)*BigInt(q)%BigInt(m))
  else x=x*q%m
 }
 return p!==2||x%2===1
}
function direct(d,t){
 let a=8n
 for(let i=0;i<8*t;i++){
  let q=(d+a-1n)/a
  if(q%2n===0n)q++
  a=a*q-d;d*=q
  if(a!==BigInt(w[(i+1)%8])||gcd(a,d)!==1n)return false
 }
 return true
}
for(let t=1;t<=2;t++){
 let lists=[]
 for(let p of [2,11,13]){
  const M=p===2?2**(10*t+2):p**(2*t),R=[]
  for(let d=p===2?1:0;d<M;d+=p===2?2:1)if(accepts(d,p,t))R.push(d)
  assert.equal(R.length,p===2?2**(4*t-1):p===11?8**t/2:4**t)
  console.log({t,p,M,count:R.length})
  lists.push([M,R])
 }
 if(t===1){
  let xs=[0],mod=1
  for(let [M,R] of lists){
   let ys=[]
   for(let x of xs)for(let y of R){
    let z=x;while(z%M!==y)z+=mod
    ys.push(z)
   }
   xs=ys;mod*=M
  }
  assert.equal(new Set(xs).size,128)
  for(let x of xs)assert(direct(BigInt(x),1))
  console.log('full modulus, least positive representative',mod,Math.min(...xs))
 }
}
