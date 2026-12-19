'use strict'
const assert=require('node:assert/strict')
const w=[8n,11n,16n,13n,16n,11n,8n,13n]
const a=i=>w[(i+8)%8]
const mod=(x,m)=>(x%m+m)%m
function inverse(x,m){
 let u=1n,v=0n,b=m
 while(b){let q=x/b;[x,b]=[b,x%b];[u,v]=[v,u-q*v]}
 assert.equal(x,1n);return mod(u,m)
}
function lift(f,x,delta,start,p,K){
 let m=p**BigInt(start)
 assert.equal(mod(f(x),m),0n)
 for(let j=start;j<K;j++){
  let u=mod((f(x+delta)-f(x))/m,p)
  x+=delta*mod(-(f(x)/m)*inverse(u,p),p)
  delta*=p;m*=p
  assert.equal(mod(f(x),m),0n)
 }
 return x
}
function even(t){
 let K=18*t+10,m=2n**BigInt(K),d=m-11n
 for(let i=8*t-2;i>=0;i-=2){
  let y=lift(z=>z*(z+a(i+2))-a(i+1)*d,1n,4n,3,2n,K)
  d=lift(z=>z*(z+a(i+1))-a(i)*y,1n,2n,1,2n,K)
 }
 return [d,m]
}
function odd(t,p){
 let K=2*t+4,m=p**BigInt(K),i=8*t+(p===11n?1:3),d=m-a(i+1)
 const F=(j,y)=>mod(y*(y+a(j+1))*inverse(a(j),m),m)
 for(;;i-=4){
  let z=i-4
  const first=({1:4n,5:1n,3:6n,7:4n})[(z+8)%8]
  let y=lift(x=>F(z+3,F(z+2,F(z+1,x)))-d,first,p,1,p,K)
  if(z<0){
   for(let j=z+1;j<0;j++)y=F(j,y)
   return [y,m]
  }
  d=lift(x=>x*(x+a(z+1))-p*y,mod(-a(z+1),p),p,1,p,K)
 }
}
function example(t){
 let d=0n,M=1n
 for(let [r,m] of [even(t),odd(t,11n),odd(t,13n)]){
  d+=M*mod((r-d)*inverse(M,m),m);M*=m
 }
 // Trim unused digits before verifying every raw remainder.
 let period=2n**BigInt(14*t+4)*143n**BigInt(2*t+1)
 d%=period;if(d<13n)d+=period
 console.log(t+' blocks',String(d))
 let b=d
 for(let i=0;i<8*t;i++){
  let q=(b+a(i+1))/a(i)
  assert.equal(a(i)*q-b,a(i+1));assert.equal(q%2n,1n)
  assert(a(i+1)<2n*a(i))
  period/=a(i)
  b=b*q%period
  assert(b%2n&&b%a(i+1)!==0n)
  if(a(i+1)%2n)assert(b%a(i+1))
 }
 if(t===1){
  let u=8n,v=d
  for(let i=0;i<8;i++){
   let q=(v+u-1n)/u;if(!(q%2n))q++
   u=u*q-v;v*=q
   let x=u,y=v;while(y)[x,y]=[y,x%y]
   u/=x;v/=x;assert.equal(u,a(i+1))
  }
 }
}
for(let t of [1,2,5,12])example(t)

let b=121229n,u=8n
for(let i=0;i<8;i++){
 let q=(b+u-1n)/u
 if(q%2n===0n)q++
 u=u*q-b;b*=q
 let r=u,s=b
 while(s)[r,s]=[s,r%s]
 u/=r;b/=r
 assert.equal(u,a(i+1))
 console.log(i+1,Number(u),b.toString().length)
}

// Auxiliary-prime experiment for the descent obstruction.
// Construct one extra block so the subsequent 11 and 13 force coprimality.
function freeze(t,primes){
 const P=primes.reduce((x,p)=>x*p,1n)
 let d=P,M=P*P
 for(let [r,m] of [even(t+1),odd(t+1,11n),odd(t+1,13n)]){
  d+=M*mod((r-d)*inverse(M,m),m);M*=m
 }
 const aux=P*143n
 for(let i=0;i<8*t;i++){
  assert(M%(2n*a(i)*aux*P)===0n)
  let q=(d+a(i+1))/a(i)
  assert(a(i)*q-d===a(i+1)&&q%2n===1n)
  for(let p of primes){
   assert(d%p===0n&&d%(p*p)!==0n&&q%p!==0n)
  }
  for(let p of [2n,11n,13n])assert(d%p!==0n&&q%p!==0n)
  M/=a(i)
  d=d*q%M
 }
 console.log('Fixed valuations checked for',8*t,'transitions')
}
freeze(12,[3n,5n,7n,17n,19n,23n,29n,31n])
