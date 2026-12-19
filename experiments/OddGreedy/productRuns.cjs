'use strict'
// Independent forward check starting at 8/d.
// Recover all possible words for one and two overlapping windows locally.
// No floating-point arithmetic is used outside the safe integer range.
const assert = require('node:assert/strict')
const W = [8,11,16,13,16,11,8,13]
const a = i => W[i%8]
const key = (x,y) => String(x)+','+String(y)

// Store the two products over each odd prime, and a shorter observation
// that still recovers a continuing row. Test both directions of the
// correspondence between words and phase-3 denominator residues.
function record(p,t) {
  const words=new Map(), inverse=new Map(), small=new Map()
  function add(x,q,continuing) {
    const full=[], short=[]
    for(let j=0;j<t;j++){
      const k=8*j+3
      const A=q[k]*q[k+1], B=q[k+2]*q[k+3]
      if(p===2) {
        full.push(key(A%128n,B%16n))
        short.push(full[j])
      } else {
        full.push(key(A%(p*p),B%(p*p)))
        short.push(String((p===13?A:B)%(p*p)))
      }
    }
    const w=full.join('/'), v=short.join('/')
    if(words.has(w))assert.equal(words.get(w),x)
    if(inverse.has(x))assert.equal(inverse.get(x),w)
    words.set(w,x)
    inverse.set(x,w)
    if(continuing){
      if(small.has(v))assert.equal(small.get(v),x)
      small.set(v,x)
    }
  }
  return {words,small,add}
}

function odd(p,t){
  const out=record(p,t)
  const M=p**(2*t+2), n=8*t+5, q=[]
  assert(Number.isSafeInteger(2*M*M))
  for(let start=0;start<M;start++){
    let d=start, m=M, x=0
    for(let i=0;i<n;i++){
      if(i===3)x=d%(M/p)
      let y=d+a(i+1)
      if(a(i)===p){
        if(y%p!==0)break
        m/=p
      } else {
        while(y%a(i))y+=m
      }
      q[i]=y/a(i)
      d=d*q[i]%m
      if(a(i+1)===p && d%p===0)break
      if(i===n-1)out.add(x,q,p===13 || (d+8)%11===0)
    }
  }
  return out
}

// At an even letter consume log2(a) bits. At the following odd letter
// the input is odd, so a representative at twice the modulus suffices
// to compute the extra bit of the output.
function binary(t,parents=[13n]){
  const out=record(2,t)
  const M=2n**BigInt(10*t+10), stride=t===1?16n:M/1024n
  const accepted=[], q=[]
  for(const base of parents)for(let d=base;d<M;d+=stride){
    let x=0n, z=d, m=M
    for(let i=0;i<8*t+5;i++){
      if(i===3)x=z%(2n**BigInt(10*t+1))
      let v=z+BigInt(a(i+1))
      const u=BigInt(a(i))
      if(i%2===0){
        if(v%(2n*u)!==u)break
        m/=u
      } else {
        m*=2n
        while(v%u)v+=m
      }
      q[i]=v/u
      z=z*q[i]%m
      if(i===8*t+4){
        accepted.push(d)
        out.add(x,q,true)
      }
    }
  }
  return {...out,accepted}
}

function product(xs,ys) {
  const pairs=new Set()
  for(const x of xs.keys())for(const y of ys.keys())pairs.add(x+'/'+y)
  return pairs
}

const single=new Map()
for(const p of [2,11,13]){
  const one=p===2?binary(1):odd(p,1)
  const two=p===2?binary(2,one.accepted):odd(p,2)
  single.set(p,one)
  const count=p===2?16:p===11?8:4
  assert.equal(one.words.size,p===11?28:count)
  assert.equal(one.small.size,count)
  assert.deepEqual(new Set(two.small.keys()),product(one.small,one.small))
  const continuations=new Set(one.small.values())
  const regular=new Map([...one.words].filter(([,x])=>continuations.has(x)))
  assert.deepEqual(new Set(two.words.keys()),product(regular,one.words))
  console.log({p,one:one.words.size,extendible:one.small.size,
    two:two.words.size,extendiblePairs:two.small.size})
}

// Assemble one genuine prefix that contains every ordered pair of
// continuing odd-prime observations. A doubled-precision Newton step
// lifts a simple root of f(x)=ax²+bx+c and the inverse of f'(x).
const {createHash}=require('node:crypto')
const mod=(x,m)=>(x%m+m)%m
const letter=i=>BigInt(a(i))
function inverse(a,m) {
  let b=m,u=1n,v=0n
  while(b){
    const q=a/b
    ;[a,b]=[b,a%b]
    ;[u,v]=[v,u-q*v]
  }
  assert.equal(a,1n)
  return mod(u,m)
}
function solver(p,M) {
  const precision=[]
  for(let m=p;m<M;){
    m=m*m
    if(m>M)m=M
    precision.push(m)
  }
  return function root(a,b,c,x) {
    assert.equal(mod((a*x+b)*x+c,p),0n)
    let v=inverse(2n*a*x+b,p)
    for(const m of precision){
      x=mod(x-(((a*x+b)*x+c)%m)*v,m)
      v=mod(v*(2n-(2n*a*x+b)*v%m),m)
    }
    assert.equal(mod((a*x+b)*x+c,M),0n)
    return x
  }
}

// Determine the eight inverse branches from the surviving local rows.
function branches(p,code){
  let x=single.get(p).small.get(code), out=[]
  assert(x!==undefined)
  if(p===2){
    let m=2048n
    for(let i=3;i<11;i+=2){
      out.push(x%4n)
      const e=letter(i+1)
      const y=x*(x+e)*inverse(letter(i),2n*m)%(2n*m)
      m=2n*m/e
      x=y*((y+letter(i+2))/e)%m
    }
  } else {
    let m=p**3
    for(let i=3;i<11;i++){
      out.push(BigInt(x%p))
      let y=x+a(i+1)
      if(a(i)===p)m/=p
      else while(y%a(i))y+=m
      x=x*(y/a(i))%m
    }
  }
  return out
}
function initial(p,codes){
  const t=codes.length
  const table=new Map([...new Set(codes)].map(c=>[c,branches(p,c)]))
  const path=codes.flatMap(c=>table.get(c))
  if(p===2){
    const m=2n**BigInt(14*t+13), solve=solver(2n,m)
    const roots=[1n,...path,1n,1n]
    let d=3n
    for(let i=8*t+4;i>=0;i-=2){
      const s=roots[i/2], b=letter(i+1), c=letter(i+2)
      const f=s*(s+c)-b*d
      assert.equal(f%8n,0n)
      const z=solve(2n,s+c/2n,f/8n,mod(f/8n,2n))
      d=solve(1n,b,-letter(i)*(s+4n*z),1n)
    }
    return [d,m]
  }
  const P=BigInt(p),m=P**BigInt(2*t+5), solve=solver(P,m)
  const roots=[...(p===11?[2n,6n,4n]:[4n,1n,11n]),...path]
  let d=p===11?7n:10n
  for(let i=roots.length-1;i>=0;i--)d=solve(1n,letter(i+1),-letter(i)*d,roots[i])
  return [d,m]
}
function construct(plan){
  let d=0n,m=1n
  for(const p of [2,11,13]){
    const [x,v]=initial(p,plan[p])
    d+=m*mod((x-d)*inverse(m,v),v)
    m*=v
  }
  return d>12n?d:d+m
}

// Recompute least odd greedy denominators with a shrinking modulus.
// Keep enough precision for all observed products, even at the end.
function check(d,plan){
  const t=plan[2].length,n=8*t+6
  let m=128n*121n*169n
  for(let i=0;i<n;i++)m*=letter(i)
  const q=[]
  for(let i=0;i<n;i++){
    d%=m
    const a=letter(i),b=letter(i+1)
    let z=(d+a-1n)/a
    if(z%2n===0n)z++
    assert.equal(a*z-d,b)
    assert.equal(m%(2n*a*b),0n)
    m/=a
    d=d*z%m
    // Here b is either an odd prime or a power of two.
    assert(b%2n===0n ? d%2n===1n : d%b!==0n)
    q.push(z%(128n*121n*169n))
    if(i%8===6 && i<8*t){
      const j=(i-6)/8,A=q[i-3]*q[i-2],B=q[i-1]*q[i]
      assert.equal(key(A%128n,B%16n),plan[2][j])
      assert.equal(String(B%121n),plan[11][j])
      assert.equal(String(A%169n),plan[13][j])
    }
  }
}

const word=[]
for(let i=0;i<32;i++){
  word.push(i)
  for(let j=i+1;j<32;j++)word.push(i,j)
}
word.push(0)
assert.equal(new Set(word.slice(1).map((x,i)=>key(word[i],x))).size,32**2)
const alphabet=p=>[...single.get(p).small.keys()].sort()
const [bits,elevens,thirteens]=[2,11,13].map(alphabet)
const plan={
  2:word.map((_,i)=>bits[i%16]),
  11:word.map(k=>elevens[k%8]),
  13:word.map(k=>thirteens[Math.floor(k/8)])
}
const start=construct(plan)
check(start,plan)
const sha256=createHash('sha256').update(String(start)).digest('hex')
assert.equal(sha256,'e33af152121d7b3e1af1af5e59627eaef5df9f40de53804ac9602dcd91483238')
console.log({windows:word.length,steps:8*word.length+6,digits:String(start).length,sha256})
if(process.argv.includes('--denominator'))console.log(String(start))
