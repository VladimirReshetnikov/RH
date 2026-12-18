import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Unclip
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation

/-!
# Simultaneous cyclotomic specialization of matrix polynomials

For a family X of integral matrix polynomials, T bounds each
initial Gauss value at the same positive slope r/L. Assume the sum
of T is at most B. One computed root Z of p-power order then works
for every member of the family. Evaluation at Z−I raises each bound
and the bound on the sum by at most 1/C. The exponent bound depends
only on p, L, C and B. The coefficients need not commute.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val lt_pw)
open PrimePowerGauss (denom denom_pos limit)
open RationalCyclicAction (power exponent power_mul period_multiple exponent_unit exponent_bound subst_power)
open RationalCyclotomicLattice (action restrict restrict_action stride stride_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T : PTm 2} {p U m H h N z K r L C B D : PTm n}

def root (p U m H h i : PTm n) := power (restrict U m p H h) m (exponent p i)
ipra_subst root [subst_power,RationalCyclotomicLattice.subst_restrict,RationalCyclicAction.subst_exponent]

theorem root_period (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hi : Γ ⊢[PRAAx] lt h D) (large : Γ ⊢[PRAAx] le D H) :
    Γ ⊢[PRAAx] matEq (power (root p U m H h i) m (pw p D)) (identityMat m) m m := by
  have a := restrict_action hp s (le_of_lt (lt_of_lt_of_le hi large))
  have e : Γ ⊢[PRAAx] pw p D*exponent p i ≐ (stride p D (succ h)*exponent p i)*pw p (succ h) := by
    ipra_lc 𝔞 (exponent p i)*natEq (stride_eq p hi)
  refine matEq_trans (power_mul _ _ _ _) ?_
  ipra_rw [e] using [subst_matEq,subst_power]
  exact period_multiple _ a.andE₂.andE₁

theorem radius_le (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r)
    (hL : Γ ⊢[PRAAx] le one L) (lo : Γ ⊢[PRAAx] le L h) :
    Γ ⊢[PRAAx] valLE (valFin one (denom p h)) (valFin r L) := by
  refine valLE_valFin _ _ _ _ (denom_pos h hp.andE₁) hL ?_
  have a := Common.pos_of_two_le hp.andE₁
  have b : Γ ⊢[PRAAx] le one (pred p) := by ipra_le sl hp.andE₁ with natEq a
  unfold denom
  ipra_le sl lo + sl (le_of_lt (lt_pw hp.andE₁ h)) +
    𝔞 (pw p h)*sl (Common.one_le_mul _ _ hr b)

theorem specialize (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p*C) B) H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one)) :
    let h := level X p U m H N z K C L B
    let i := select X T p U m H h N z K
    Γ ⊢[PRAAx] le L h ⋏ lt h (limit L (p*C) B) ⋏ lt i (pw p h) ⋏
      lt (exponent p i) (pw p (succ h)) ⋏ val p (exponent p i) ≐ zero ⋏
      matEq (power (root p U m H h i) m (pw p (limit L (p*C) B))) (identityMat m) m m ⋏
      valLE (valFin one (denom p h)) (valFin r L) ⋏ each X T p U m H h N z K i C ⋏
      valLE (newSum X p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) := by
  have c := le_trans Common.one_le_two hC
  have a := level_spec hp hN c hr hL t cap
  have b := ready_of_targets hp s hN hr hL a.andE₁ (le_of_lt (lt_of_lt_of_le a.andE₂.andE₁ large)) t
  have hi := select_lt X T U m H (level X p U m H N z K C L B) N z K hp.andE₁
  have e := common_column hp.andE₁ c b a.andE₂.andE₂
  exact .andI a.andE₁ (.andI a.andE₂.andE₁ (.andI hi (.andI (exponent_bound hp.andE₁ hi)
    (.andI (exponent_unit _ hp.andE₁) (.andI (root_period _ hp s a.andE₂.andE₁ large)
      (.andI (radius_le hp hr hL a.andE₁)
        (unclip hC (valIsFin_of_valLE_fin cap (valFin_isFin B one)) e)))))))

#print axioms root_period
#print axioms radius_le
#print axioms specialize

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
