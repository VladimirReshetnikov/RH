import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRoots

/-! The split neighbor needs two extra digits before the first Hensel step.
Repeat the square lift at p², then restrict the result to p³. -/
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

variable {M H z : PTm n}

def cube (p : PTm n) := p*(p*p)
def multCube (p q : PTm n) := multiplier p q * (p*p+p+one)
def rootCube (p q : PTm n) :=
  lift (p*p) (num 9239) (multiplier p q*(p+one)) (radical p q)
def halfCube (p q : PTm n) := one + num 9239 * multCube p q
def alphaCube (p q : PTm n) := positive (halfCube p q) (rootCube p q)
def betaCube (p q : PTm n) := negative (cube p) (halfCube p q) (rootCube p q)

ipra_subst cube
ipra_subst multCube [subst_multiplier]
ipra_subst rootCube [subst_lift, subst_multiplier, subst_radical]
ipra_subst halfCube [subst_multCube]
ipra_subst alphaCube [subst_positive, subst_halfCube, subst_rootCube]
ipra_subst betaCube [subst_negative, subst_cube, subst_halfCube, subst_rootCube]

theorem cube_pos (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] cube p ≐ succ (pred (cube p)) :=
  Common.pos_mul (prime_eq_succ_pred hp) (square_positive hp)

theorem cube_factor (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] cube p ≐ two*num 9239*multCube p q+one := by
  unfold cube multCube
  ipra_lc 𝔞 (p*p+p+one) * natEq (progression_factor hq a)

theorem cube_root (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] dvd (cube p) (rootCube p q*rootCube p q+num 9239) := by
  have b : Γ ⊢[PRAAx] p*p ≐ two*num 9239*(multiplier p q*(p+one))+one := by
    ipra_lc 𝔞 (p+one) * natEq (progression_factor hq a)
  have e := eq_of_dvd' (Common.pos_mul (square_positive hp) (square_positive hp))
    (lifted_square (square_positive hp) b (radical_square hp hq a))
  refine dvd_of_eq' (cube_pos hp)
    (w := p*quo (rootCube p q*rootCube p q+num 9239) (p*p*(p*p))) (e.eqTrans ?_)
  unfold cube rootCube
  ipra_ring

theorem cube_half (hq : Γ ⊢[PRAAx] le one q) (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] two*halfCube p q ≐ cube p+one := by
  unfold halfCube
  ipra_lc -natEq (cube_factor hq a)

theorem cube_roots (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let A := alphaCube p q
    let B := betaCube p q
    let M := cube p
    Γ ⊢[PRAAx] (rem (A+B) M ≐ rem one M) ⋏ (rem (A*B) M ≐ rem (num 2310) M) ⋏
      (rem A M ≐ rem (B+rootCube p q) M) :=
  let u := cube_pos hp
  let h := cube_half hq a
  .andI (conjugate_sum u h _) (.andI (conjugate_product u h (cube_root hp hq a))
    (conjugate_difference u h _))

#print axioms cube_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
