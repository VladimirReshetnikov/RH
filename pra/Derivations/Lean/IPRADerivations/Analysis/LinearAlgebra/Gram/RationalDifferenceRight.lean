import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingShear
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedPair

/-! # Moving a metric factor through the difference of two maps

With H pulled back along U, the pairing difference on the right
uses only (U − V) Y. The restriction of W to this family suffices
to factor the difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockRank (restricted_product)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G G' H U V W Y S b m : PTm n}

theorem difference_right (X : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (g : Γ ⊢[PRAAx] matEq G (matMul G' W b b b) b b)
    (act : Γ ⊢[PRAAx] matEq (matMul W (matMul (matSub U V b b) Y b b m) b b m)
      (matMul (matMul (matSub U V b b) Y b b m) S b m m) b m) :
    Γ ⊢[PRAAx] matEq (pairingDifference G H U V X Y b m)
      (matMul (pairingDifference G' (metricGram G' U b b) U V X Y b m) S m m m) m m := by
  refine matEq_trans (difference_image_right X Y m hu)
    (matEq_trans (restricted_product (transpose (matMul U X b b m) b m) m g act) ?_)
  exact matMul_congr_left S m m m
    (matEq_symm (difference_image_right X Y m (matEq_refl (metricGram G' U b b) b b)))

#print axioms difference_right

end LeanProofs.IPRA.Analysis.PairedDiscriminants
