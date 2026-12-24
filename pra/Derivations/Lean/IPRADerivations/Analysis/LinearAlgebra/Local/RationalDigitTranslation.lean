import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitJoin
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Translating a refined box by a multiple of its radix

Subtracting c times the center leaves the residue column unchanged.
For the zero word this gives an exact dilation of the coarse column. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open LeanProofs.IPRA.Foundations
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L c : PTm n}

def refined (C d L c w r : PTm n) :=
  matSub (column d (L*c) (WordZip.join L c d w r)) (scaleMat (natCode c) C d one) d one

ipra_subst refined [RationalMatrixTraceAndProjectors.subst_matSub,subst_column,WordZip.subst_join,
  RationalMatrixScaling.subst_scaleMat,RationalSignedInteger.subst_natCode]

theorem split_refined (C d w r : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] matEq (refined C d L c w r)
      (matAdd (scaleMat (natCode c) (matSub (column d L w) C d one) d one)
        (column d c r) d one) d one := by
  unfold refined
  refine matEq_trans (matSub_congr_matEq (matEq_of_eq (joined d w r hL hc)) (matEq_refl _ _ _)) ?_
  ipra_mat_expr

theorem refined_zero (C d w : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] matEq (refined C d L c w zero)
      (scaleMat (natCode c) (matSub (column d L w) C d one) d one) d one :=
  matEq_trans (split_refined C d w zero hL hc)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_of_eq (zero_column d c)))
      (matAdd_zero_right _ _ _))

#print axioms subst_refined
#print axioms split_refined
#print axioms refined_zero

end LeanProofs.IPRA.Analysis.RationalDigitColumns
