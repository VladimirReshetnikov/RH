import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors

/-! # Comparing two integral column changes through a common family

The index of the change defining W enters quadratically. For X we
use only that its change has nonzero integer determinant. The Gram
determinant of the common family may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open GaussianRationalL1 (scalarAbs)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_split)
open RationalArgmin (denominator_positive)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_refl rationalEq_trans)
open RationalGramFactors (disc)
open RationalLiftChainExchange (metricGram_congr_matEq determinant_metricGram_right_factor)
open RationalMatrixAlgebra (matEq matMul matEq_refl determinant_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem change (H F W A b p : PTm n)
    (eq : Γ ⊢[PRAAx] matEq W (matMul F A b p p) b p)
    (int : Γ ⊢[PRAAx] integerMatrix A p) :
    Γ ⊢[PRAAx] magnitude (disc H W b p)*denominatorOf (disc H F b p) ≐
      magnitude (determinant A p)*magnitude (determinant A p)*magnitude (disc H F b p)*
        denominatorOf (disc H W b p) := by
  have gram := metricGram_congr_matEq (matEq_refl H b b) eq
  have factor := rationalEq_trans (determinant_congr_matEq _ _ p gram)
    (determinant_metricGram_right_factor H F A b p)
  have den := determinant_denominator_one A p int
  have cleared := RationalSplitFractions.split_eq (denominator_positive (determinant A p))
    (denominator_positive (determinant A p)) (denominator_positive (disc H F b p))
    (denominator_positive (disc H W b p)) (abs_split factor)
    (rationalEq_refl (scalarAbs _)) (rationalEq_refl (scalarAbs _))
    (rationalEq_refl (scalarAbs _)) (rationalEq_refl (scalarAbs _))
  have unit := (congrMul den den).eqTrans (one_mul one)
  exact (congrMul (.eqRefl _) ((congrMul unit (.eqRefl _)).eqTrans (one_mul _)).eqSymm).eqTrans cleared

private theorem compare {x y z u v w i j D : PTm n}
    (hv : Γ ⊢[PRAAx] le one v) (hw : Γ ⊢[PRAAx] le one w)
    (hj : Γ ⊢[PRAAx] le one j)
    (hx : Γ ⊢[PRAAx] x*v ≐ j*j*y*u) (hz : Γ ⊢[PRAAx] z*v ≐ i*i*y*w)
    (low : Γ ⊢[PRAAx] le (D*w) z) :
    Γ ⊢[PRAAx] le (D*u) (pw i two*x) := by
  have middle : Γ ⊢[PRAAx] le (D*v) (i*i*y) := by
    apply Common.mul_cancel_le hw
    refine le_congr (by ipra_ring) (hz.eqTrans (by ipra_ring)) (mul_le_mul_right v low)
  have upper : Γ ⊢[PRAAx] le (y*u) (x*v) := by
    refine le_congr (one_mul _) ((mul_assoc _ _ _).eqSymm.eqTrans hx.eqSymm)
      (mul_le_mul_right (y*u) (Common.one_le_mul j j hj hj))
  ipra_rw [Common.pw_two i]
  apply Common.mul_cancel_le hv
  ipra_le 𝔞 u * sl middle + 𝔞 i * 𝔞 i * sl upper

theorem common_index (H F X W A B b p I D : PTm n)
    (fx : Γ ⊢[PRAAx] matEq X (matMul F B b p p) b p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b p p) b p)
    (ia : Γ ⊢[PRAAx] integerMatrix A p) (ib : Γ ⊢[PRAAx] integerMatrix B p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B p))
    (idx : Γ ⊢[PRAAx] magnitude (determinant A p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b p)) (magnitude (disc H W b p))) :
    Γ ⊢[PRAAx] le (D*denominatorOf (disc H X b p)) (pw I two*magnitude (disc H X b p)) := by
  have wh := (change H F W A b p fw ia).eqTrans
    (congrMul (congrMul (congrMul idx idx) (.eqRefl _)) (.eqRefl _))
  exact compare (denominator_positive (disc H F b p)) (denominator_positive (disc H W b p))
    nz (change H F X B b p fx ib) wh low

#print axioms common_index

end LeanProofs.IPRA.Analysis.RationalCommonIndex
