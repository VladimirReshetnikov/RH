import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedError

/-! # Approximate weights selected by two Boolean tests

Agreement of the tests is needed only on the support of the second
weight. Multiplication by a coded bit can recode the weight, which
leaves the rational difference used in the error bound unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 15800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra

open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open GaussianRationalL1 (subst_scalarAbs)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (multiply_zero_left rationalEq_of_eq rationalEq_trans
  rationalEq_multiply_one_left subtract_rationalEq_congr)
open RationalFiniteSum (near)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b c W V T : PTm n}

theorem natCode_selected (W : PTm n) (bb : Γ ⊢[PRAAx] Bit b) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode b) W) (condVal b W scalarZero) := by
  ipra_cases bb as [off,on]
  · exact rationalEq_of_eq (ipra_chain [multiply_congr (natCode_congr off) (.eqRefl W),
      multiply_zero_left W,← condVal_zero off])
  exact rationalEq_trans (rationalEq_of_eq (multiply_congr (natCode_congr on) (.eqRefl W)))
    (rationalEq_trans (rationalEq_multiply_one_left W) (rationalEq_of_eq (condVal_one on).eqSymm))

private theorem selected_zero (bb : Γ ⊢[PRAAx] Bit b) (z : Γ ⊢[PRAAx] V ≐ scalarZero) :
    Γ ⊢[PRAAx] condVal b V scalarZero ≐ scalarZero := by
  ipra_cases bb as [off,on] with [z]
  · exact condVal_zero off
  exact (condVal_one on).eqTrans z

theorem near_selected (ht : Γ ⊢[PRAAx] le one T)
    (bb : Γ ⊢[PRAAx] Bit b) (bc : Γ ⊢[PRAAx] Bit c)
    (h : Γ ⊢[PRAAx] near W V T ⋏ (b ≐ c ⋎ V ≐ scalarZero)) :
    Γ ⊢[PRAAx] near (multiply (natCode b) W) (multiply (natCode c) V) T := by
  have same : Γ ⊢[PRAAx] condVal b V scalarZero ≐ condVal c V scalarZero := by
    ipra_cases h.andE₂ as [eq,z] with [bb,bc]
    · exact condVal_congr eq (.eqRefl _) (.eqRefl _)
    exact (selected_zero bb z).eqTrans (selected_zero bc z).eqSymm
  have mask := near_mask (X := W) (Y := V) ht bb (.impI h.andE₁.wk)
  have sub := subtract_rationalEq_congr (natCode_selected W bb) (natCode_selected V bc)
  unfold near
  ipra_rw [sub] using [subst_rationalLE,subst_scalarAbs]
  exact near.congr (.eqRefl _) same mask

#print axioms natCode_selected
#print axioms near_selected

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
