import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTorsionDistances
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLifting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePartSum
import IPRADerivations.AnalyticNumberTheory.Primes.Bertrand.BertrandFactor

/-!
# The shifted grid U^(1+pi)−I for a prime-power torsion action

Every node has normalized determinant valuation 1/d where d=(p−1)p^h.
The valuation of the gap from i to i+k depends only on k. It equals
p·p^vₚ(k)/d whenever 0<k<p^h.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one val_mul val_zero_of_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.BertrandFactor (val_self)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part val_lt)
open RationalLocalTiltingDescent (matSub_common_right)
open private matSub_anti from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
open private det_val_matNeg from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLifting
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPrimeValuation (nonzero value congr_value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p m h i k : PTm n}

def exponent (p i : PTm n) := one + p*i
ipra_subst exponent

def gridNode (U m p i : PTm n) := matSub (power U m (exponent p i)) (identityMat m) m m
ipra_subst gridNode [subst_matSub,subst_power,subst_exponent,subst_identityMat]

theorem exponent_pos (p i : PTm n) : Γ ⊢[PRAAx] le one (exponent p i) := le_add_right _ _

theorem exponent_bound (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (pw p h)) :
    Γ ⊢[PRAAx] lt (exponent p i) (pw p (succ h)) := by
  unfold exponent
  ipra_le 𝔞 p*sl hi + sl hp with natEq (pw_succ p h)

theorem exponent_unit (i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] val p (exponent p i) ≐ zero := by
  have r := (Division.div_mod_add_mul (x := one) (k := i) (Common.pos_of_two_le hp)).andE₂
  exact val_zero_of_not_dvd hp (Common.pos_of_one_le (exponent_pos _ _))
    (.impI ((not_dvd_one hp.wk).impE (r.wk.eqSymm.eqTrans Prf.hyp0)))

theorem grid_radius (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (per : Γ ⊢[PRAAx] matEq (power U m (pw p (succ h))) (identityMat m) m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (power U m (pw p h)) m) m)) :
    let x := determinant (gridNode U m p i) m
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (ZT.ofNat (pred p*pw p h) * value p x) (ZT.ofNat m) := by
  have e := exponent_unit i hp.andE₁
  have s := torsion_radius h hp per free (exponent_pos p i)
    (le_congr e.eqSymm (.eqRefl _) (zero_le h))
  have a := det_val_matNeg hp s.andE₁
  have b := congr_value _ _ _ hp a.andE₁
    (determinant_congr_matEq _ _ _ (matSub_anti (identityMat m) (power U m (exponent p i)) m m))
  have c := s.andE₂
  ipra_rw [e,pw_zero,Common.mul_one_right] at c using [ZT.subst_eq,ZT.subst_ofNat]
  refine .andI b.andE₁ (ZT.derive ?_)
  unfold gridNode
  rw [ZT.toZ_mul,ZT.toZ_eq b.andE₂,ZT.toZ_eq a.andE₂,← ZT.toZ_mul,ZT.toZ_eq c]

theorem exponent_distance (i p k : PTm n) :
    Γ ⊢[PRAAx] exponent p (i+k) ≐ exponent p i + p*k := by
  unfold exponent
  ipra_ring

theorem val_step (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] val p (p*k) ≐ succ (val p k) :=
  (val_mul hp (Common.pos_of_two_le hp.andE₁) (Common.pos_of_one_le hk)).eqTrans
    ((congrAdd (val_self hp) (.eqRefl _)).eqTrans (by ipra_ring))

theorem step_order (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (small : Γ ⊢[PRAAx] lt k (pw p h)) :
    Γ ⊢[PRAAx] le (val p (p*k)) h :=
  le_congr (val_step hp hk).eqSymm (.eqRefl _) (val_lt hp.andE₁ hk small)

theorem grid_distance (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (per : Γ ⊢[PRAAx] matEq (power U m (pw p (succ h))) (identityMat m) m m)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (power U m (pw p h)) m) m))
    (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k (pw p h)) :
    let x := determinant (matSub (gridNode U m p i) (gridNode U m p (i+k)) m m) m
    Γ ⊢[PRAAx] nonzero x ⋏
      ZT.eq (ZT.ofNat (pred p*pw p h) * value p x) (ZT.ofNat (m*(p*part p k))) := by
  have ht := Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) hk
  have d := torsion_distance (exponent p i) h hp per free ht (step_order hp hk small)
  have a := matSub_common_right (Γ := Γ) (power U m (exponent p i))
    (power U m (exponent p (i+k))) (identityMat m) m m
  have b := determinant_congr_matEq _ _ _ a
  ipra_rw [exponent_distance] at b using
    [RationalArgmin.subst_rationalEq,subst_determinant,subst_matSub,subst_power]
  have c := congr_value _ _ _ hp d.andE₁ b
  have e := d.andE₂
  ipra_rw [val_step hp hk,pw_succ p (val p k),mul_comm (pw p (val p k)) p] at e using
    [ZT.subst_eq,ZT.subst_ofNat]
  unfold gridNode
  ipra_rw [exponent_distance] using
    [subst_nonzero,subst_value,ZT.subst_eq,ZT.subst_mul,subst_determinant,subst_matSub,subst_power]
  refine .andI c.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_mul,ZT.toZ_eq c.andE₂,← ZT.toZ_mul,ZT.toZ_eq e]
  rfl

#print axioms exponent_unit
#print axioms grid_radius
#print axioms grid_distance

end LeanProofs.IPRA.Analysis.RationalCyclicAction
