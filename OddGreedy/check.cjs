const assert=require('node:assert/strict')
const gcd=(a,b)=>b?gcd(b,a%b):a
const odd=a=>a%2n?a:a/2n
function roots(m){
 let r=0
 for(let i=0n;i<m;i++)if((i*i+3n)%m===0n)r++
 return r
}
// Direct algorithm using only the fraction. Stop before numbers explode.
function direct(a,d,L){
 const out=[a]
 for(let i=0;i<L&&a;i++){
  let q=(d+a-1n)/a
  if(!(q%2n))q++
  let u=a*q-d,v=d*q,h=gcd(u,v)
  a=u/h;d=v/h;out.push(a)
 }
 return out
}
// Evaluate the prescribed recurrence modulo a shrinking modulus.
function test(A,B,q,L){
 let m=(6n*odd(A)*odd(B))**BigInt(L+1)
 for(let i=0;i<L;i++){
  let [a,b,g]=i%2?[B,A,1n]:[A,B,3n]
  if((q*q+3n)%odd(b))return false
  // Retain enough precision for division by g*b.
  let t=a*(q*q+3n)/(g*b)-q
  m/=gcd(m,g*b)
  q=t%m
 }
 return true
}
function lift(A,B,L,all=false){
 let Q=[3n],M=6n
 for(let i=0;i<L;i++){
  let m=odd(i%2?A:B),R=[]
  for(let q of Q)for(let j=0n;j<m;j++)
   if(test(A,B,q+j*M,i+1))R.push(q+j*M)
  assert.equal(R.length,Q.length*roots(m))
  M*=m;Q=all?R:[R[0]]
 }
 return [Q,M]
}
let pairs=[]
for(let a=2n;a<=149n;a++)for(let b=a/2n+1n;3n*b<2n*a;b++)
 if(gcd(a,b)==1n&&a*b%4n==2n&&a*b%3n&&roots(odd(a))&&roots(odd(b)))pairs.push([a,b])
console.log(pairs.length,pairs.slice(0,5))
for(let [a,b] of pairs){
 let [Q,M]=lift(a,b,6,true)
 for(let q of Q){
  let d=a*q-3n*b
  assert.deepEqual(direct(a,d,6),[a,b,a,b,a,b,a])
 }
 if(a==43n)console.log("seventh",Q.map(q=>direct(a,a*q-3n*b,7)[7]).filter(x=>x==2n).length); if(a==43n)console.log('six tests',Q.length,M,'min d',a*Q.reduce((x,y)=>x<y?x:y)-3n*b)
}
let [Q,M]=lift(43n,26n,100)
let d=43n*Q[0]-78n
console.log('100 tests',Q[0],d)
assert.deepEqual(direct(43n,d,10),Array.from({length:11},(_,i)=>i%2?26n:43n))

// Independent modular fraction algorithm.  No prescribed quotient recurrence.
// d mod 2*a*raw suffices for the raw numerator and reduction.
// Budget 2*43*26*3 per step (raw is 78 or 43 on this path).
function verify(d,L){
 let a=43n,m=(2n*43n*26n*3n)**BigInt(L+1)
 for(let i=0;i<L;i++){
  d%=m
  let r=(a-d%(2n*a)+2n*a)%(2n*a)
  let q=(d+r)/a
  assert.equal(m%(a*r),0n)
  let h=gcd(r,d*q)
  a=r/h;d=d*q/h;m/=2n*43n*26n*3n
  assert.equal(a,i%2?43n:26n)
 }
}
verify(d,100)
console.log('100 fraction transitions verified')


// For 43,26 each large-to-small edge here touches an internal even center.
for(let L of [2,4,6]){
 let [qs,M]=lift(43n,26n,L-1,true),hits=0
 for(let q of qs)for(let j=0n;j<43n;j++){
   let start=43n*(q+j*M)-78n
   if(direct(43n,start,L)[L]===43n)hits++
 }
 assert.equal(hits,42*qs.length)
 console.log(L,hits,'of',43*qs.length)
}
