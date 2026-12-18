'use strict'
// Search the nonnegative z for which T^7(z) is an integer.
// See Polynomial.md for the reduction. The endpoint may hide one bad period.
const assert=require('node:assert/strict')
const W=[8n,11n,16n,13n,16n,11n,8n,13n]
const a=i=>W[i%8]
const mod=(x,m)=>(x%m+m)%m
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

// Odd primes. Start at phase 3 and lift one digit at a time. For odd k,
// check the input of the next division by p. For even k check phase 3.
function odd(p,n){
  let S=[0n],m=1n
  for(let k=1;k<=2*n;k++){
    m*=p
    const steps=[]
    let r=m*p
    const end=8*Math.floor(k/2)+3+(k%2===1?(p===11n?6:4):0)
    for(let i=3;i<end;i++){
      const v=a(i)===p?p:1n
      r/=v
      steps.push([a(i+1),v,r,inv(a(i)/v,r)])
    }
    assert.equal(r,p)
    const target=p===11n&&k%2===0?7n:(p-a(end+1)%p)%p
    const next=[]
    for(const x of S){
      nextDigit: for(let y=x;y<m;y+=m/p){
        let d=(205n+286n*y)%(m*p)
        for(const [b,v,R,u] of steps){
          if((d+b)%v)continue nextDigit
          d=d*((d+b)/v)*u%R
        }
        if(d===target)next.push(y)
      }
    }
    S=next
    if(k%2===0)assert.equal(S.length,(p===11n?8:4)**(k/2))
  }
  return S
}

// Exact modular multiplication at 2 using two 26-bit limbs.
const base=2**26, M=base*base
function mul(x,y){
  const l=x%base, h=y%base
  const mid=(Math.floor(x/base)*h+Math.floor(y/base)*l)%base
  return (mid*base+l*h)%M
}
const i11=Number(inv(11n,BigInt(M))), i13=Number(inv(13n,BigInt(M)))
function binary(pairs){
  let S=new Float64Array([1]), m=2
  for(let j=0;j<pairs;j++){
    const e=j%4===0||j%4===3?16:8
    const next=new Float64Array(2*S.length)
    let idx=0
    const big=m*(e/2)
    for(let t=0;t<S.length;t++)for(let x=S[t];x<big;x+=m){
      let d=x
      for(let i=0;i<j;i++){
        const b=i%2===0?i13:i11,c=i%2===0?11:13
        const u=i%4===0||i%4===3?16:8
        const y=mul(mul(d,d+u),b)
        d=mul(y,y+c)/u
      }
      const r=d%e
      if(e===16?(r===7||r===9):(r===1||r===7))next[idx++]=x
    }
    assert.equal(idx,next.length)
    S=next
    m=big
  }
  assert(m<=M)
  return {xs:S,m:m/2}
}

function endpoint(z,n){
  let m=286n
  for(let i=3;i<8*n+3;i++)m*=a(i)
  let x=205n+286n*z,first=n
  for(let i=3;i<8*n+3;i++){
    x%=m
    const u=a(i), r=x*(x+a(i+1))
    if(r%u!==0n)return null
    m/=u
    x=r/u%m
    if(x%2n===0n)first=Math.min(first,Math.floor((i-3)/8))
    if(i%8===2&&x%286n!==205n)return null
  }
  return first
}

function sieve(X) {
  const H=11n**6n, K=11n**4n, Q=13n**14n, L=H*Q
  const {xs,m}=binary(20)
  const M0=BigInt(m)
  assert.equal(M0,2n**50n)
  assert(X<M0*L)
  // For each admissible X_0 mod 2^51, determine z/L mod 2^50.
  const u=inv(143n*L,M0)
  for(let i=0;i<xs.length;i++)xs[i]=Number(mod(((BigInt(xs[i])-205n)/2n)*u,M0))
  xs.sort()
  const elevens=odd(11n,5), thirteens=odd(13n,7)
  // Cache the allowed high four digits of z in base 11 for each prefix.
  const groups=new Map()
  for(const x of elevens){
    const low=x%H
    if(!groups.has(low))groups.set(low,new Uint8Array(Number(K)))
    groups.get(low)[Number(x/H)]=1
  }
  assert.equal(groups.size,512)
  console.log('Sieve lists',xs.length,groups.size,elevens.length,thirteens.length)
  const iQ=inv(Q,H), iL=inv(L,M0)
  const limit=Number(X/L), step=Number(Q%K)
  assert(Number.isSafeInteger(limit*step+Number(K)))
  const fullModulus=H*K*11n**4n
  const results=[]
  // If the extra 11-adic digits pass, replay the full test at 11
  // before paying for the remaining two-adic steps.
  function pass11(z) {
    let m=11n*fullModulus,d=(205n+286n*z)%m
    for(const [b,v,r,k] of localSteps){
      const f=d*(d+b)
      if(f%v)return false
      d=f/v*k%r
    }
    return d===7n
  }
  const localSteps=[]
  let r=11n*fullModulus
  for(let i=3;i<59;i++){
    const v=a(i)===11n?11n:1n
    r/=v
    localSteps.push([a(i+1),v,r,inv(a(i)/v,r)])
  }
  assert.equal(r,11n)
  let joined=0, extra=0, final=0
  for(const [x,allowed] of groups)for(const y of thirteens){
    const w=y+Q*mod((x-y)*iQ,H)
    const start=Number(w*iL%M0)
    const high=Number(w/H%K)
    let lo=0,hi=xs.length
    while(lo<hi){
      const mid=(lo+hi)>>1
      if(xs[mid]<start)lo=mid+1
      else hi=mid
    }
    for(let j=lo;j<lo+xs.length;j++){
      const shift=j<xs.length?xs[j]-start:xs[j-xs.length]+m-start
      if(shift>limit)break
      joined++
      if(!allowed[(high+step*shift)%14641])continue
      const z=w+L*BigInt(shift)
      if(z>X)continue
      extra++
      if(!pass11(z))continue
      final++
      const periods=endpoint(z,7)
      if(periods!==null)results.push([z,periods,endpoint(z,8)])
    }
  }
  results.sort(([a],[b])=>a<b?-1:a>b?1:0)
  console.log({X,joined,extra,final,results})
  return results
}
assert.deepEqual(sieve(5n*10n**32n),[
  [64783979283151853364488527573539n,7,null],
  [71405136627408122614097070222010n,6,null],
  [148540241275643918594474820575458n,6,null],
  [224874656402047427787959093647418n,7,null],
  [466899923103713897120943193758059n,7,null]
])
