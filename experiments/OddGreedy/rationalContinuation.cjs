'use strict'
// W continued over the rationals. The calculation after the first
// nonintegral choice represents a different process from odd greedy.
const assert=require('node:assert/strict')
const W=[8n,11n,16n,13n,16n,11n,8n,13n]
const a=i=>W[(i+8)%8],mod=(x,m)=>(x%m+m)%m
function inv(x,m){
  let u=1n,v=0n,b=m
  while(b){
    const q=x/b
    ;[x,b]=[b,x%b]
    ;[u,v]=[v,u-q*v]
  }
  assert.equal(x,1n)
  return mod(u,m)
}
function lift(f,x,dx,start,p,K){
  let m=p**BigInt(start)
  assert.equal(mod(f(x),m),0n)
  while(start++<K){
    const slope=mod((f(x+dx)-f(x))/m,p)
    x+=dx*mod(-(f(x)/m)*inv(slope,p),p)
    dx*=p
    m*=p
    assert.equal(mod(f(x),m),0n)
  }
  return x
}
function binaryStart(t){
  const K=14*t+7,m=2n**BigInt(K)
  let d=45n
  for(let i=8*t-2;i>=0;i-=2){
    const y=lift(z=>z*(z+a(i+2))-a(i+1)*d,1n,4n,3,2n,K)
    d=lift(z=>z*(z+a(i+1))-a(i)*y,1n,2n,1,2n,K)
  }
  return [d,m]
}
function oddStart(t,p){
  const K=2*t+1,m=p**BigInt(K)
  const F=(j,x)=>x*(x+a(j+1))*inv(a(j),m)%m
  let y=p===11n?2n:1n
  for(let i=8*t-(p===11n?3:1);;i-=4){
    const d=lift(x=>x*(x+a(i+1))-p*y,m-a(i+1),p,1,p,K)%m
    const j=i-4
    const seed=({1:4n,5:1n,3:6n,7:4n})[(j+8)%8]
    y=lift(x=>F(j+3,F(j+2,F(j+1,x)))-d,seed,p,1,p,K)
    if(j<0){
      for(let k=j+1;k<0;k++)y=F(k,y)
      return [y,m]
    }
  }
}
function build(t){
  let d=0n,M=1n
  for(const [z,m] of [binaryStart(t),oddStart(t,11n),oddStart(t,13n)]){
    d+=M*mod((z-d)*inv(M,m),m)
    M*=m
  }
  return d>12n?d:d+M
}
function check(t,d){
  let m=2n**BigInt(14*t+7)*143n**BigInt(2*t+1)
  for(let i=0;i<8*t;i++){
    d%=m
    if(i===8*t-2)assert.equal(d%11n,2n)
    assert.equal(m%(a(i)*286n),0n)
    assert.equal(gcd(d,286n),1n)
    let q=(d+a(i)-1n)/a(i)
    if(q%2n===0n)q++
    assert.equal(q*a(i)-d,a(i+1))
    assert.equal(gcd(q,286n),1n)
    d*=q
    m/=a(i)
  }
  assert.equal(d%128n,45n)
  assert.equal(d%11n,10n)
  assert.equal(d%13n,1n)
  assert.equal(m,128n*143n)
  // Compare one more true step with the first nonintegral forced choice.
  const q=(d+11n)/8n
  assert.equal(gcd(q,286n),1n)
  assert.equal((d*q+16n)%11n,1n)
}
function gcd(x,y){
  while(y)[x,y]=[y,x%y]
  return x
}
function exact(d,t){
  let n=d,m=1n
  const v=[]
  for(let i=0;i<8*t+6;i++){
    const x=n+a(i+1)*m,z=m*a(i),g=gcd(x,z)
    const u=x/g
    assert.equal(gcd(u,286n*n),1n)
    if(i<8*t)assert.equal(z/g,1n)
    else v.push(z/g)
    n*=u
    m*=z/g
  }
  assert.deepEqual(v.slice(0,4),[1n,11n,22n,3146n])
  console.log('Denominators of six forced choices after the first block:',v.map(String))
}
for(const t of [1,2,6,12,50]){
  const d=build(t)
  check(t,d)
  console.log('Genuine prefix',8*t+1,'d',t<=2?String(d):String(d).length+' digits')
  if(t===1)exact(d,t)
}
