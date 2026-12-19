'use strict'
// Exact search for the least d > 12 beginning with six W periods.
// See PrimeTest.md. No floating-point rounding is used for the residue lists.
const assert=require('node:assert/strict')
const W=[8n,11n,16n,13n,16n,11n,8n,13n]
const a=i=>W[i%8]
function inv(x,m){
  let b=m,u=1n,v=0n
  while(b){
    const q=x/b
    ;[x,b]=[b,x%b]
    ;[u,v]=[v,u-q*v]
  }
  assert.equal(x,1n)
  return (u%m+m)%m
}

// Test n divisions by p. At 11 and 13 we stop at the last such
// division. For 2, n counts the even-numerator steps.
function checker(p,depth,n) {
  const steps=[]
  let m=p**BigInt(depth),left=n
  for(let i=0;left;i++){
    let u=a(i),b=a(i+1),v=1n
    while(u%p===0n){u/=p;v*=p}
    if(v>1n)left--
    assert.equal(m%v,0n)
    m/=v
    if(p===2n && b%2n===0n)m*=2n
    if(p===2n)assert(m>=2n)
    steps.push([b,v,m,inv(u,m)])
  }
  return x=>{
    for(const [b,v,M,unit] of steps){
      const y=x+b
      if(y%v!==0n)return false
      if(p===2n && (y/v)%2n!==1n)return false
      if(M===1n)return true
      x=x*(y/v)*unit%M
    }
    return true
  }
}

// Lift by extending the possible starting residues at each successive
// test. No need to generate a full cartesian product across primes.
function odd(p,n){
  let S=[0n],m=1n
  for(let k=1;k<=n;k++){
    const ok=checker(p,k,k),next=[]
    for(const x of S)for(let y=x;y<p*m;y+=m)if(ok(y))next.push(y)
    S=next
    m*=p
    // At 11 a singular phase-6 root may pass its final test only.
    if(p===13n)assert.equal(S.length,2**k)
    if(p===11n&&k%2===0)assert.equal(S.length,2**(3*k/2-1))
  }
  return S
}
function binary(n){
  let S=[13n],m=16n,depth=4
  for(let i=1;i<n;i++){
    const power=a(2*i)/2n
    depth+=power===4n?2:3
    const ok=checker(2n,depth,i+1),next=[]
    for(const x of S)for(let y=x;y<power*m;y+=m)if(ok(y))next.push(y)
    S=next
    m*=power
    assert.equal(S.length,2**i)
  }
  return {S,m}
}
function verify(d,t){
  // Recover greedy choices from scratch and check each actual cancellation.
  let M=48n*11n*13n*W.reduce((x,y)=>x*y,1n)**BigInt(t)
  assert(d>12n && d%2n===1n)
  for(let j=0;j<8*t;j++){
    d%=M
    let q=(d+a(j)-1n)/a(j)
    if(q%2n===0n)q++
    assert.equal(a(j)*q-d,a(j+1))
    assert.equal(M%(2n*a(j)),0n)
    assert.equal(M%(a(j)*a(j+1)),0n)
    d*=q
    M/=a(j)
    if(a(j+1)%2n===0n)assert(d%2n===1n)
    else assert(d%a(j+1)!==0n)
  }
  assert.equal(d%48n,21n)
}
function solve(bin,R,S,t,k,X){
  const P=11n**BigInt(k),Q=13n**BigInt(2*t),L=P*Q
  const J=11n**BigInt(2*t), all11=new Set(R)
  const short11=[...new Set(R.map(x=>x%P))]
  const {S:B,m}=bin, U=inv(L,m),V=inv(P,Q)
  assert(m<=2n**52n && X<L*m)
  const sorted=Float64Array.from(B,x=>Number(x*U%m)).sort()
  const ok=checker(2n,10*t+2,4*t)
  const end=Number(X/L)
  assert(end<Number(m))
  let count=0,hits=0,success=[]
  for(const x of short11)for(const y of S){
    const z=x+P*(((y-x)*V%Q+Q)%Q)
    const start=Number(z*U%m)
    let lo=0,hi=sorted.length
    while(lo<hi){
      const mid=(lo+hi)>>1
      if(sorted[mid]<start)lo=mid+1
      else hi=mid
    }
    for(let idx=lo;idx<lo+sorted.length;idx++){
      const shift=idx<sorted.length ? sorted[idx]-start : sorted[idx-sorted.length]+Number(m)-start
      if(shift>end)break
      const d=z+L*BigInt(shift)
      if(d<=12n||d>X)continue
      count++
      if(!all11.has(d%J))continue
      hits++
      if(!ok(d))continue
      verify(d,t)
      success.push(d)
    }
  }
  success.sort((x,y)=>x<y?-1:x>y?1:0)
  console.log({t,limit:X,binary:B.length,odd:short11.length*S.length,count,hits,total:success.length,first:success[0]})
  return success
}
const t=6
const R=odd(11n,2*t),S=odd(13n,2*t)
console.log('Odd-prime lists:',R.length,S.length)
const bin=binary(20)
console.log('Binary list:',bin.S.length)
assert.deepEqual(solve(bin,R,S,t,6,10n**29n),[28884359134893534944640755037n])
