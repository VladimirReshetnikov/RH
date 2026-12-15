import IPRADerivations.Algebra.FiniteSeries.RationalRootAddition
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Transporting a bounded rational sum to the coefficient algebra

A termwise comparison gives both integrality of the cleared sum and
its image. The number of terms need not be the clearing exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply subst_multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral subst_integral)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (sum subst_sum)
open LeanProofs.IPRA.Analysis.RationalGaussianRealPart (rational_sum_zero)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledEntry (p k F R S X i x a : PTm n) :=
  integral p (multiply (natCode (pw p i)) x) ⋏ a ≐ scaledRationalAt p k F R S X i x

omit [Coefficients] [ModularCoefficients] in
ipra_subst scaledEntry [subst_integral,subst_multiply,subst_natCode,pw,subst_scaledRationalAt]

omit [ModularCoefficients] in
theorem scaled_entry_congr {p k F R S X i x y a b : PTm n}
    (ex : Γ ⊢[PRAAx] x ≐ y) (ea : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] scaledEntry p k F R S X i y b) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i x a := by
  ipra_rw [ex,ea] using [subst_scaledEntry]
  exact h

theorem scaled_entry_add {p k F R S X i x y a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] scaledEntry p k F R S X i x a)
    (hy : Γ ⊢[PRAAx] scaledEntry p k F R S X i y b) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i
      (LeanProofs.IPRA.Analysis.RationalArithmetic.add x y) (coeffAdd (pw p k) F a b) := by
  have e := scaled_rational_add p k F R S X i x y hp hx.andE₁ hy.andE₁
  exact .andI e.andE₁ ((sum_congr _ _ hx.andE₂ hy.andE₂).eqTrans e.andE₂)

theorem scaled_rational_sum (f g : PTm 2) (p k F R S X i N x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      scaledEntry (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift X) (Syn.shift i) (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i (sum f N x) (coeffSum g (pw p k) F N y) := by
  ipra_induct_upto N (⟨⟨trivial,trivial⟩,trivial⟩) using [subst_scaledEntry,subst_sum,subst_coeffSum]
  · refine scaled_entry_congr (rational_sum_zero f _) (coeff_sum_zero g _ _ _) ?_
    have e := scaled_rational_zero p k F R S X i hp
    exact .andI e.andE₁ e.andE₂.eqSymm
  · ipra_step [ih,hi] with [hp] using [subst_scaledEntry,subst_sum,subst_coeffSum]
    refine scaled_entry_congr (LeanProofs.IPRA.Analysis.RationalFiniteSum.sum_succ f _ _) (coeff_sum_succ g _ _ _ _) ?_
    exact scaled_entry_add hp ih (h.allOpen.wk2.impE hi)

#print axioms scaled_entry_congr
#print axioms scaled_entry_add
#print axioms scaled_rational_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
