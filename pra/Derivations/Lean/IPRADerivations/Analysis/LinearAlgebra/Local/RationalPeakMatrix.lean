import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailScaleVolume
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalSpectralBound

/-! # The determinant budget for one distinguished pair of rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalSpectralBound (weight_bound)
open RationalTailScale (matrix subst_matrix integer_matrix weight_matrix dimension weight_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X r d L : PTm n}

/-- Leave the two coordinates of the chosen place unchanged and multiply
every other coordinate by X^r. -/
def peakMatrix (G X r : PTm n) := matrix G two (two * pred r) (pw X r)

ipra_subst peakMatrix [subst_matrix,pw]

theorem peak_matrix (ig : Γ ⊢[PRAAx] integerRect G d d)
    (dim : Γ ⊢[PRAAx] d ≐ two*r) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] integerRect (peakMatrix G X r) d d ⋏
      weight (peakMatrix G X r) d ≐ pw (pw X r) (two * pred r) * weight G d := by
  have size := dimension dim hr
  ipra_rw [size] at ig using [subst_integerRect]
  ipra_rw [size] using [subst_integerRect,subst_weight,subst_peakMatrix,pw]
  exact .andI (integer_matrix _ ig) (weight_matrix _ ig)

theorem peak_budget (ig : Γ ⊢[PRAAx] integerRect G d d)
    (nz : Γ ⊢[PRAAx] le one (weight G d)) (cap : Γ ⊢[PRAAx] entries G d d L)
    (dim : Γ ⊢[PRAAx] d ≐ two*r) (hr : Γ ⊢[PRAAx] le one r) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le one (weight (peakMatrix G X r) d) ⋏
      le (weight (peakMatrix G X r) d) (pw (d * L * pw X (pred r)) d) := by
  have eq := (peak_matrix (X := X) ig dim hr).andE₂
  exact .andI (le_congr (.eqRefl _) eq.eqSymm
    (Common.one_le_mul _ _ (pw_one_le (pw_one_le hx r) _) nz))
    (le_congr eq.eqSymm (.eqRefl _) (weight_budget dim hr (weight_bound ig cap)))

#print axioms peak_matrix
#print axioms peak_budget

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
