import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMiddleRecovery
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDualColumns

/-! # Recover the retained part modulo the standard isotropic columns

On the kernel of the constraint and the original negative coordinate,
reinserting the retained rows only removes the dual coordinate. The sign
of the standard columns makes this an addition. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat subst_hcatMat subst_subMat)
open RationalBlockPartitions (upper lower split_rows subst_upper)
open RationalBlockTriangular (zeroMat matAdd matMul_vcat_left matMul_hcat_vcat matMul_zero_left
  matMul_zero_right matEq_vcatMat matAdd_congr_matEq matAdd_zero_right subst_zeroMat subst_matAdd
  subst_matNeg)
open RationalLocalInversion (scaleMat_mul_right scaleMat_eq_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N h k a b m X d p g t r : PTm n}

private theorem recover_top (width : Γ ⊢[PRAAx] b ≐ k+(h+h))
    (hz : Γ ⊢[PRAAx] matEq (matMul (RationalBlockMatrices.hcatMat (lastBlock N k h)
      (zeroMat h a) h b a) X h (b+a) m) (zeroMat h m) h m) :
    let E := insertPositive N k h a
    let W := retain k h a
    Γ ⊢[PRAAx] matEq (matMul E (matMul W X (k+h) (b+a) m) (b+a) (k+h) m)
      (vcatMat (matMul (upper b a) X b (b+a) m) (zeroMat a m) b a m) (b+a) m := by
  intro E W
  ipra_rw [width] at hz using [subst_matEq,subst_matMul,subst_hcatMat]
  ipra_rw [width] using [subst_matEq,subst_matMul,RationalBlockMatrices.subst_vcatMat,subst_upper]
  let w := k+(h+h)
  let L := lastBlock N k h
  have split := matEq_trans (matMul_congr_right (Γ := Γ)
    (RationalBlockMatrices.hcatMat L (zeroMat h a) h w a) h (w+a) m (split_rows X w a m))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ h w a m)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ h m) (matMul_zero_left _ _ _ _))
        (matAdd_zero_right _ h m)))
  have eq := recover_middle (matEq_trans (matEq_symm split) hz)
  refine matEq_trans (matMul_congr_right E _ _ _ (matMul_assoc (keep k h) (upper w a) X
    (k+h) w (w+a) m)) ?_
  exact matEq_trans (matMul_vcat_left _ _ _ w a (k+h) m)
    (matEq_vcatMat eq (matMul_zero_left _ _ _ _))

private theorem on_blocks (pos : Γ ⊢[PRAAx] p ≐ k+h)
    (hz : Γ ⊢[PRAAx] matEq (matMul (negativeProjection N k p h r) X h (p+h+(r+r)) m)
      (zeroMat h m) h m)
    (hc : Γ ⊢[PRAAx] matEq (matMul (rows P p h r).constraint X r (p+h+(r+r)) m) (zeroMat r m) r m) :
    let d := p+h+(r+r)
    let E := insertPositive N k h (r+r)
    let W := retain k h (r+r)
    let Y := matMul (rows P p h r).dual X r d m
    Γ ⊢[PRAAx] matEq (matMul E (matMul W X p d m) d p m)
      (matAdd X (matMul (standardColumns p h r d) Y d r m) d m) d m := by
  intro d E W Y
  let Z := lower (p+h) (r+r)
  have width := (congrAdd pos (.eqRefl h)).eqTrans (add_assoc k h h)
  have eq := recover_top width hz
  ipra_rw [←pos] at eq using [subst_matEq,subst_matMul]
  have gone := matEq_trans (matEq_symm (matMul_assoc (upper r r) Z X r (r+r) d m)) hc
  have dual := matMul_assoc (Γ := Γ) (lower r r) Z X r (r+r) d m
  exact matEq_trans eq (matEq_symm (matEq_trans
    (matAdd_congr_matEq (matEq_refl X d m) (matMul_congr_right _ d r m dual)) (cancel_dual p h gone)))

theorem kernel_decomposition (rank : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h))
    (hz : Γ ⊢[PRAAx] matEq (matMul (coordinates P N g t h).negPart X h d m) (zeroMat h m) h m)
    (hc : Γ ⊢[PRAAx] matEq (matMul (coordinates P N g t h).constraint X (t*h) d m)
      (zeroMat (t*h) m) (t*h) m) :
    let k := monus g one*h
    let r := t*h
    let E := insertPositive N k h (r+r)
    let W := retain k h (r+r)
    let Y := matMul (coordinates P N g t h).dual X r d m
    Γ ⊢[PRAAx] matEq (matMul E (matMul W X (g*h) d m) d (g*h) m)
      (matAdd X (matMul (standardColumns (g*h) h r d) Y d r m) d m) d m := by
  intro k r E W Y
  have eq : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le rank).eqTrans (add_comm _ _)
  have pos : Γ ⊢[PRAAx] g*h ≐ k+h := (congrMul eq (.eqRefl h)).eqTrans (by unfold k; ipra_ring)
  have mul := matEq_trans (matMul_congr_left X h d m (matEq_symm (scaled_projection P rank size hn)))
    (matEq_trans (scaleMat_mul_right _ _ _ h d m)
      (matEq_trans (RationalLocalInversion.scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) hz)
        (matEq_trans (scaleMat_eq_mul_left (natCode N) _ h m) (matMul_zero_right _ _ _ _))))
  ipra_rw [size] at mul using [subst_matEq,subst_matMul]
  ipra_rw [size] at hc using [subst_matEq,subst_matMul]
  dsimp only [Y,standardColumns]
  ipra_rw [size] using [subst_matEq,subst_matMul,subst_matAdd,subst_matNeg,subst_subMat]
  exact on_blocks (P := middleChange P N k h) pos mul hc

#print axioms kernel_decomposition

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
