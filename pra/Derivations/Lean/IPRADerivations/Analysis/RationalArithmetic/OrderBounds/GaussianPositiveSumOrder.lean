import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Each nonnegative Gaussian summand is below the whole sum

Project the entries to rational real coordinates. Projection commutes
with the actual sum, so the scalar entry bound applies without a new
induction or a canonicality assumption on the entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianPositiveSumOrder

open_ipra

open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFiniteSum (sum)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianRealPart (realBody real_sum)
open RationalNonnegativeFiniteSums (entry_le_sum)
open RationalRepresentationOrder (rationalLE_zero_of_nonneg_num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem real_at (t : PTm 2) (i x : PTm n) :
    inst2 (realBody t) i x = fstT (inst2 t i x) := by
  simp only [realBody,inst2,subst_fstT]

theorem projected_rows (t : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] positiveTerms t N x) :
    Γ ⊢[PRAAx] nonnegativeRows (realBody t) N x := by
  unfold nonnegativeRows
  ipra_enter [hj]
  rw [real_at]
  exact rationalLE_zero_of_nonneg_num (h.allOpen.wk.impE hj).andE₂

theorem term_le_sum (t : PTm 2) (N x i : PTm n) (h : Γ ⊢[PRAAx] positiveTerms t N x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (fstT (inst2 t i x)) (fstT (sum t N x)) := by
  have bound := entry_le_sum (realBody t) i N x hi (projected_rows t N x h)
  rw [real_at] at bound
  exact rationalLE_congr (.eqRefl _) (real_sum t N x).eqSymm bound

#print axioms projected_rows
#print axioms term_le_sum

end LeanProofs.IPRA.Analysis.GaussianPositiveSumOrder
