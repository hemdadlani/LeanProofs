import Std

/- Finite certificates for JointPrimes.md. Coverage of the interval uses
   both C searches. The kernel replays the finalists with the exact
   numerator rule, without the optimized local prefilters. -/
namespace JointPrimes

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def finalists : List Nat := [
  582055518150665745460917804218044954,
  1533070791685283009379083244959772826,
  2198635582426059583899522712159900186,
  2514920118416661450750008516055185771,
  3030651424378184867178974634576691426,
  5277333114756977376255277268807086627,
  7032370563324675759238403224740205626,
  9480520225818317254821089475797674682,
  9621668294231458187211999897195862074,
  15243093137959846264557457395387987098,
  18196729223636617674028559949960174475,
  19872497958638051905117335638868875322,
  21620872242720051281971652717025409187,
  23248930652135279059844992011269705882,
  24013149681366446692292102143044705154,
  27137381071008691639882544959248332674,
  28867726433166003345530486673634302818,
  29373981280228721061994780357089314018,
  29894184055861450646183449788933695683,
  33210917964758592851624353076798599322,
  33780102305881285077503540966346388538,
  34629558040592683231227938357542231203,
  38232616069132103534432006975867089154,
  39817147790388833629634765931023895226,
  40063994577858862146426607735467071371,
  43389358660333665537859617839971253411,
  44299828261605440594001299049226865338,
  44546098467610985858352869969991342443,
  47529014497687823005939196228633826562,
  47735301903885384059010223023492953346,
  53210698712120594457149071616314870458,
  56295380279311741979436369882176393474,
  60691890676772328401988138887364448514,
  60750128277067034445756267163436936387,
  62070453677630819445228653046722348258,
  63289823028091795079347291952720329067,
  63461080170700971421686342104223947618,
  65934741586575883751133886530283508291,
  66338176076120919833494289282382978914,
  70002211833680107247079463617037119642,
  72530841577694298315573950363904809123,
  72920985501082289714339613597259348131,
  73004595932636071830048200971189230755,
  75126294311332771162567077524094614795,
  75699540239273195605262858440976325515,
  75897210656819963549538820017529419834,
  75973059760193508291370842382949640387,
  76716685026606124144305923664315627787,
  77535009920161700759892836795305102531,
  78300864357280228005199818591036382371,
  79781730216382131820867139319044990699,
  80377910996929021718981175870798596291,
  82556738686443897084188913708704624898,
  85555451181051461750162844149636262586,
  85739135937589929829271491942089732634,
  93200478324757690404650703618292314659,
  95800777915449102846708549210728591618,
  97953989100644152100835807503374366059,
  99501118486197304392059513419344928610]

def w (i : Nat) := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!

-- The retained modulus is divisible by 286 times the product of all
-- remaining divisors. Stop at the first nonunit or nonintegral choice.
def firstMiss (z : Nat) : Nat := Id.run do
  let mut m := 286*(13*16*11*8*13*8*11*16)^8
  let mut d := 205+286*z
  for i in [:64] do
    let h := d+w (i+1)
    let a := w i
    if h%a != 0 then return i+1
    let q := h/a
    if q%2 == 0 || q%11 == 0 || q%13 == 0 then return i+1
    m := m/a
    d := d*q%m
  return 65

theorem misses :
    finalists.length = 59 ∧
    finalists.map firstMiss = [39,39,36,39,35,47,41,36,41,35,43,41,40,49,35,43,43,37,39,39,37,37,43,41,41,41,41,41,36,
      37,36,39,43,39,37,41,43,35,43,39,51,41,43,41,41,36,43,39,39,37,40,39,37,35,39,39,37,37,39] ∧
    finalists.all (fun z => firstMiss z ≤ 51) = true := by decide +kernel

-- An independent local replay with D = u/v, v a p-adic unit. Keep a
-- full spare digit at the end and perform no modular inversions.
def localTest (z p steps : Nat) : Bool := Id.run do
  let part := fun b : Nat => if b%p == 0 then b else 1
  let mut m := p
  for i in [:steps] do m := m*part (w i)
  let mut u := (205+286*z)%m
  let mut v := 1
  for i in [:steps] do
    let a := w i
    let c := part a
    let h := u+w (i+1)*v
    if h%c != 0 then return false
    m := m/c
    u := u*(h/c)%m
    v := v*v*(a/c)%m
    if u%p == 0 then return false
  if p == 11 then return u%p == 7*v%p
  if p == 13 then return (u+w (steps+1)*v)%p == 0
  return true

set_option maxHeartbeats 30000000 in
theorem local_checks : finalists.all (fun z =>
    localTest z 2 64 && localTest z 11 32 && localTest z 13 84 &&
    !(localTest z 11 64)) = true := by decide +kernel

-- CRT reduction used for the forward search. If the odd residue is
-- base, writing a small representative as base+L*s forces its shift
-- into the sieve interval. inv is the inverse of L modulo P.
theorem shift {P L inv base z s x X : Nat} (l : 0 < L)
    (inverse : L * inv % P = 1) (rep : z = base + L*s)
    (even : z%P = x%P) (bound : z ≤ X) (small : X < L*P) :
    s < P ∧ s ≤ (X-base)/L ∧ (base*inv+s)%P = x*inv%P := by
  have lt : s < P := Nat.lt_of_mul_lt_mul_left (by omega : L*s < L*P)
  refine ⟨lt, (Nat.le_div_iff_mul_le l).mpr ?_, ?_⟩
  · rw [Nat.mul_comm]
    omega
  · calc
      _ = (base*inv + (L*inv)*s)%P := by
        rw [Nat.add_mod _ (L*inv*s), Nat.mul_mod (L*inv), inverse, Nat.one_mul, Nat.mod_mod,
          ← Nat.add_mod]
      _ = z*inv%P := by rw [rep, Nat.add_mul, Nat.mul_right_comm L s inv]
      _ = x*inv%P := by rw [Nat.mul_mod, even, ← Nat.mul_mod]

theorem sizes :
    14641 = 11^4 ∧ 13^7 = 62748517 ∧
    10^38 / (11^4*13^21) < 2^35 ∧
    10^38 + 2*(11^4*13^21) < 2^128 ∧
    13^22 < 2^82 ∧ 11^17 < 2^59 ∧ 3*13^33 < 2^128 := by decide +kernel

theorem analytic_constants :
    1024*121 = 123904 ∧ 16*8 = 128 ∧
    128^12 < 123904^5 ∧ 13^2 < 2^1152 ∧
    16*49*78 < 13^2*36*11 ∧ 128*13^2 < 148^2 ∧
    2^877 < 13^237 ∧
    (237*1152*19 - 877*14)*10000 < 2696*877*1152*19 := by decide +kernel

end JointPrimes
