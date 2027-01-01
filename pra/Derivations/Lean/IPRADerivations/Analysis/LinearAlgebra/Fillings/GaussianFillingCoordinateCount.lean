import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoordinates
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers
import IPRADerivations.Core.SumOrder

/-! # Coordinate count for square matrices of bounded dimensions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F M N : PTm n}

/-- Each of the M blocks uses at most N² coordinates, even if some are empty. -/
theorem coordinateCount_le (hf : Γ ⊢[PRAAx] dimensions F M N) :
    Γ ⊢[PRAAx] le (coordinateCount F M) (M*N*N) := by
  refine le_congr (.eqRefl _) (mul_assoc M N N).eqSymm
    (sum_le_uniform_bound coordinateLength (x := F) (N := M) ?_)
  ipra_enter [hp] with [hf] using [subst_dimensions]
  rw [coordinateLength_at]
  have h := dimension_le hf hp
  exact Common.mul_le_mul h h

/-- An assignment to blocks of bounded dimension bounds every column as well. -/
theorem dimensions_of_assignment {D d y : PTm n} {g : PTm 2}
    (hf : Γ ⊢[PRAAx] dimensions F M N) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    Γ ⊢[PRAAx] dimensions D d N := by
  unfold dimensions
  ipra_enter [hi] with [hf,c,h] using [subst_dimensions,subst_covers,subst_assignedDimensions]
  ipra_scope i sh Δ
  refine le_congr (assigned_dimension_at h hi).eqSymm (.eqRefl _) (dimension_le hf ?_)
  ipra_elim c at i with [hi] using [covers,subst_inst2]

#print axioms coordinateCount_le
#print axioms dimensions_of_assignment

end LeanProofs.IPRA.Analysis.GaussianFillingAction
