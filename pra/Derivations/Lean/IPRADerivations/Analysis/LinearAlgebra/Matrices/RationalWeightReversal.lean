import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixWeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignPermutation

/-! # Reverse the sign of a weighted matrix contribution

The two weights need only represent the same rational. Zero weights
require no relation between the underlying matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalFubini (row_entry)
open RationalArgmin (left rationalEq)
open RationalBlockTriangular (matNeg subst_matNeg)
open RationalDivision (rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)
open RationalLocalExceptional (scaleMat_neg)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b A B m d : PTm n}

theorem weighted_sign (balance : Γ ⊢[PRAAx] rationalEq b a)
    (flip : Γ ⊢[PRAAx] neg (rationalEq a scalarZero) ⟶ matEq B (matNeg A m d) m d) :
    Γ ⊢[PRAAx] matEq (scaleMat b B m d) (matNeg (scaleMat a A m d) m d) m d := by
  refine matEq_trans ?_ (scaleMat_neg _ _ _ _)
  ipra_rcases eq_or_ne (left a scalarZero) (left scalarZero a) as nil | nz with [balance,flip]
  · have off (X : PTm n) {c : PTm n} {Δ : List (Fm PTm n)}
        (hc : Δ ⊢[PRAAx] rationalEq c scalarZero) :=
      matEq_trans (scaleMat_congr_matEq hc (matEq_refl X m d)) (scale_zero X m d)
    exact matEq_trans (off _ (rationalEq_trans balance nil)) (matEq_symm (off _ nil))
  exact scaleMat_congr_matEq balance (flip.impE nz)

variable {W F : PTm 2} {k j i z x : PTm n}

def weightAt (W : PTm 2) (k j z : PTm n) := inst2 W k (pairT j z)

ipra_subst weightAt [subst_inst2]

theorem distributed_sign (balance : Γ ⊢[PRAAx] rationalEq (weightAt W k j z) (weightAt W k i z))
    (flip : Γ ⊢[PRAAx] neg (rationalEq (weightAt W k i z) scalarZero) ⟶
      matEq (inst2 F j x) (matNeg (inst2 F i x) m m) m m) :
    let V := GaussianRationalFubini.rowBody (distributed W F)
    let y := pairT k (weightsData m z x)
    Γ ⊢[PRAAx] matEq (inst2 V j y) (matNeg (inst2 V i y) m m) m m := by
  intro V y
  have e (t : PTm n) : Γ ⊢[PRAAx] inst2 V t y ≐
      scaleMat (weightAt W k t z) (inst2 F t x) m m :=
    (row_entry (distributed W F) k t _).eqTrans (distributed_at _ _ _ _ _ _ _)
  ipra_rw [e j,e i] using [subst_matEq,subst_matNeg]
  exact weighted_sign balance flip

#print axioms weighted_sign
#print axioms distributed_sign

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
