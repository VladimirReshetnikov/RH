import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalMomentBudgets
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameBound

/-! # Moving a common sample factor through the frame contribution

The frame amount is linear in the cardinality parameter. Replacing
the middle order B by the full sample size B U therefore allows a
factor U on the left of the same link estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (frameCost)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame (amount subst_amount)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr natCode_nonnegative)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V U D X Y L J B s C N P Q b k f ρ : PTm n}

theorem scale_upper (U : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode X) L) (natCode Y)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (U*X)) L) (natCode (U*Y)) :=
  rationalLE_congr ((multiply_associative _ _ _).eqSymm.eqTrans
    (multiply_congr (natCode_multiply _ _) (.eqRefl _))) (natCode_multiply _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative U) h)

theorem scale_frame (e : Γ ⊢[PRAAx] J ≐ B*U)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode (V*D)) L)
      (natCode (X*amount B s C N P Q b k f ρ))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (V*U*D)) L)
      (natCode (X*amount J s C N P Q b k f ρ)) := by
  refine rationalLE_congr (multiply_congr (natCode_congr ?_) (.eqRefl _))
    (natCode_congr ?_) (scale_upper U h)
  · ipra_ring
  ipra_rw [e] using [subst_amount]
  unfold amount frameCost
  ipra_ring

#print axioms scale_frame

end LeanProofs.IPRA.Analysis.PairedDiscriminants
