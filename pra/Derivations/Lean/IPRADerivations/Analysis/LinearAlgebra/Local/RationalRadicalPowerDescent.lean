import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalPowerStep

/-! # Integrality from a common denominator for powers

If T^i clears all powers of Y through exponent 2^i, then T^(i-1)
clears them through 2^(i-1). The bound on the exponent makes the
whole descent a bounded induction, including for variable i. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_succ power_zero)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a m T Y i j : PTm n}

def clearedPowers (p T Y m i : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  let h := s m
  Fm.all (lt (var 0) (s (succ (pw two i))) ⟶ integralRect (s p)
    (matMul (power (s T) h (s i)) (power (s Y) h (var 0)) h h h) h h)

ipra_subst clearedPowers [subst_integralRect,subst_matMul,subst_power,pw]

theorem clearedPowers_at (h : Γ ⊢[PRAAx] clearedPowers p T Y m i)
    (hj : Γ ⊢[PRAAx] le j (pw two i)) :
    Γ ⊢[PRAAx] integralRect p (matMul (power T m i) (power Y m j) m m m) m m := by
  ipra_elim h at j with [Common.lt_succ_of_le hj] using
    [clearedPowers,subst_integralRect,subst_matMul,subst_power,pw]

private theorem twice_le (b : Γ ⊢[PRAAx] le j (pw two i)) :
    Γ ⊢[PRAAx] le (j+j) (pw two (succ i)) := by
  ipra_rw [pw_succ] using [pw]
  exact le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add b b)

theorem halve_powers (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m Y) (h : Γ ⊢[PRAAx] clearedPowers p T Y m (succ i)) :
    Γ ⊢[PRAAx] clearedPowers p T Y m i := by
  unfold clearedPowers
  ipra_enter [hj] with [hp,s,r,t,it,reg,h] using [subst_prime,subst_isCommRatAlg,subst_radicalAt,
    subst_inRegAlg,subst_integralRect,subst_matMul,subst_power,subst_clearedPowers,pw]
  have b := Common.le_of_lt_succ hj
  have doubled := twice_le b
  exact radical_power_step hp s r t it reg
    (clearedPowers_at h (le_trans (le_add_right _ _) doubled)) (clearedPowers_at h doubled)

theorem power_descent (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m Y) :
    Γ ⊢[PRAAx] clearedPowers p T Y m i ⟶ bound p Y m m (ZT.ofNat zero) := by
  ipra_binduct i using [subst_clearedPowers,subst_bound]
  · ipra_enter [h] with [hp]
    have b := clearedPowers_at h (pw_one_le Common.one_le_two zero)
    ipra_rw [power_succ Y m zero,power_zero T m,power_zero Y m] at b using
      [subst_integralRect,subst_matMul,subst_power]
    exact of_equal hp (matEq_symm (matEq_trans (matMul_id_left _ _ _) (matMul_id_right _ _ _)))
      (of_integral hp b)
  · ipra_step [ih] with [hp,s,r,t,it,reg] using [subst_prime,subst_isCommRatAlg,subst_radicalAt,
      subst_inRegAlg,subst_integralRect,subst_clearedPowers,subst_bound]
    exact .impI (ih.wk.impE (halve_powers hp.wk s.wk r.wk t.wk it.wk reg.wk .hyp0))

#print axioms subst_clearedPowers
#print axioms clearedPowers_at
#print axioms halve_powers
#print axioms power_descent

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
