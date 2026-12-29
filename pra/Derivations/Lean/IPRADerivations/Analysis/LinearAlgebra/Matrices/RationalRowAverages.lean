import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # Scaling and averaging within a common row space

Row inclusion for the sum suffices for its average. This also holds
when the sum is read only on an upper left rectangular block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq reciprocal)
open RationalGreedySubspaceSelection (matSum matAvg)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at scaleMat_eq_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A B b m r M R N y : PTm n}

theorem inRows_scale (c : PTm n) (h : Γ ⊢[PRAAx] inRows B A b m r) :
    Γ ⊢[PRAAx] inRows B (scaleMat c A r m) b m r :=
  inRows_of_matEq (scaleMat_eq_mul_left c A r m) (inRows_mul _ _ h)

theorem inRows_scale_rect (c : PTm n) (hr : Γ ⊢[PRAAx] le r R) (hm : Γ ⊢[PRAAx] le m M)
    (h : Γ ⊢[PRAAx] inRows B A b m r) :
    Γ ⊢[PRAAx] inRows B (scaleMat c A R M) b m r := by
  refine inRows_of_matEq ?_ (inRows_scale c h)
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hr,hm] using [subst_cell,subst_rationalEq,subst_scaleMat]
  apply rationalEq_of_eq
  exact (scaleMat_at _ _ _ _ _ _ (lt_of_lt_of_le hi hr) (lt_of_lt_of_le hj hm)).eqTrans
    (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm

theorem inRows_matAvg_of_matSum (h : Γ ⊢[PRAAx] inRows B (matSum F N y m) b m m) :
    Γ ⊢[PRAAx] inRows B (matAvg F N y m) b m m :=
  inRows_scale (reciprocal (natCode N)) h

theorem inRows_matAvg (h : Γ ⊢[PRAAx] eachInRows F N y B b m m) :
    Γ ⊢[PRAAx] inRows B (matAvg F N y m) b m m :=
  inRows_matAvg_of_matSum (inRows_matSum h)

theorem inRows_matAvg_rect (hr : Γ ⊢[PRAAx] le r M) (hm : Γ ⊢[PRAAx] le m M)
    (h : Γ ⊢[PRAAx] eachInRows F N y B b m r) :
    Γ ⊢[PRAAx] inRows B (matAvg F N y M) b m r :=
  inRows_scale_rect (reciprocal (natCode N)) hr hm (inRows_matSum_rect hr hm h)

#print axioms inRows_scale
#print axioms inRows_scale_rect
#print axioms inRows_matAvg_of_matSum
#print axioms inRows_matAvg
#print axioms inRows_matAvg_rect

end LeanProofs.IPRA.Analysis.RationalInnerInverse
