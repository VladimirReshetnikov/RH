import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveAction

/-! # Integral negative rows before and after transport

The positive transport fixes the entire negative row of the chart.
Consequently clearing by N works on the transported basis even when
the transport itself has denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (lower)
open RationalBlockTriangular (zeroMat matMul_zero_right matEq_hcatMat)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_rect_of_matEq)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k h N g u t X : PTm n}

theorem fixed_negative (P N A r : PTm n) (dim : Γ ⊢[PRAAx] p ≐ k+h) :
    let x := rows (middleChange P N k h) p h r
    let F := extendPositive A (correction A N k p h) p h r
    let d := p+h+(r+r)
    Γ ⊢[PRAAx] matEq (matMul x.negPart F h d d) x.negPart h d := by
  intro x F d
  let L := lower p h
  let M := middleChange P N k h
  let Z := zeroMat h (r+r)
  let Y := hcatMat (lastPositive N k h) (identityMat h) h p h
  have eq := matEq_trans (matMul_hcat_right (Γ := Γ) L M (zeroMat (p+h) (r+r)) h (p+h) (p+h) (r+r))
    (matEq_hcatMat (negative_row P N dim) (matMul_zero_right _ _ _ _))
  exact matEq_trans (matMul_congr_left F h d d eq)
    (matEq_trans (matMul_hcat_blockDiag Y Z _ _ h (p+h) (r+r))
      (matEq_trans (matEq_hcatMat (correction_fixes A N k p h) (matMul_id_right Z h (r+r)))
        (matEq_symm eq)))

theorem transported_negative (P A : PTm n) (pos : Γ ⊢[PRAAx] le one g)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) (hn : Γ ⊢[PRAAx] le one N)
    (ix : Γ ⊢[PRAAx] integerRect X (u*h) (u*h)) :
    let x := coordinates P N g t h
    let d := u*h
    let F := matMul (positiveAction A N g t h) X d d d
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode N) (matMul x.negPart F h d d) h d) h d ⋏
      integerRect (scaleMat (natCode N) x.negPart h d) h d := by
  intro x d F
  have dim : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := by
    have e := (eq_add_of_le pos).eqTrans (add_comm _ _)
    exact (congrMul e (.eqRefl h)).eqTrans (by ipra_ring)
  have width : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h) := by unfold d; ipra_rw [size]; ipra_ring
  have fixed : Γ ⊢[PRAAx] matEq (matMul x.negPart (positiveAction A N g t h) h d d) x.negPart h d := by
    ipra_rw [width] using [subst_matEq,subst_matMul]
    exact fixed_negative P N A (t*h) dim
  have eq := matEq_trans (matEq_symm (matMul_assoc x.negPart _ X h d d d))
    (matMul_congr_left X h d d fixed)
  exact .andI (integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) eq) (integral_products P pos size hn ix).andE₂)
    (coordinates_integral P pos size hn).andE₂

#print axioms fixed_negative
#print axioms transported_negative

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
