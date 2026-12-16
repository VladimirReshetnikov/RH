import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramResidueFamily

/-! # Normalize the index used for Gram residues

A trace pairing contains the field discriminant once per field
dimension. Remove this factor before using the determinant to
encode the lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B X Y L D u v h q G H C : PTm n}

open RationalIntegralAdjugate (subst_weight)
open RationalMetricPairing (GramFamily subst_pairing)

theorem gram_residue_bound {Q : PTm n} (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (pair : Γ ⊢[PRAAx] multiplicationPair E H h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (ih : Γ ⊢[PRAAx] integerMatrix H h)
    (invH : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H h)) (natCode one))
    (it : Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ix : Γ ⊢[PRAAx] integerRect X (u*h) q) (iy : Γ ⊢[PRAAx] integerRect Y (u*h) q)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (ay : Γ ⊢[PRAAx] matEq (matMul A B (u*h) (v*h) q) Y (u*h) q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L (u*h) q (v*h)) A (u*h) (v*h))
    (inv : Γ ⊢[PRAAx] matEq (matMul D Y q (u*h) q) (identityMat q) q q) :
    let T := basisTraceGram E C h
    let d := magnitude (determinant T h)
    let r := count A u v h
    let U := determinant (pairing (traceForm T G u h) X Y (u*h) q) q
    let V := determinant (pairing (traceForm (twist C H h) G u h) X Y (u*h) q) q
    (Γ ⊢[PRAAx] nonzero U) →
    (Γ ⊢[PRAAx] le (magnitude U) (Q * pw d r)) →
    (Γ ⊢[PRAAx] integerMatrix (pairing (traceForm (twist C H h) G u h) X Y (u*h) q) q ⋏
      nonzero V ⋏ le (magnitude V) Q) := by
  intro T d r U V nz size
  have scale := trace_pair_index field star pair ic ih invH it hg ig ix iy ha ay ya inv nz
  have eq := scale.andE₂.andE₁
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl one) eq nz)
  have ir := (trace_order star pair ic ih invH it hg).andE₁
  refine .andI (integral_trace_pair ir ig ix iy) (.andI scale.andE₂.andE₂.andE₁ ?_)
  exact Common.mul_cancel_le pos (le_congr (eq.eqTrans (mul_comm _ _)) (mul_comm _ _) size)

theorem gram_checks {F : GramFamily} {N x Q : PTm n}
    (form : Γ ⊢[PRAAx] inst1 F.form x ≐ G) (columns : Γ ⊢[PRAAx] inst1 F.columns x ≐ X)
    (ambient : Γ ⊢[PRAAx] inst1 F.ambient x ≐ u) (width : Γ ⊢[PRAAx] inst1 F.width x ≐ q)
    (ix : Γ ⊢[PRAAx] integerRect X u q)
    (bound : Γ ⊢[PRAAx] integerMatrix (pairing G X X u q) q ⋏
      nonzero (determinant (pairing G X X u q) q) ⋏ le (magnitude (determinant (pairing G X X u q) q)) Q)
    (rows : Γ ⊢[PRAAx] F.family.columns N x) :
    Γ ⊢[PRAAx] F.checks N x Q := by
  unfold GramFamily.checks
  dsimp only
  ipra_rw [form,columns,ambient,width] using [subst_pairing,RationalIntegralBlocks.subst_integerRect,
    RationalDeterminantPrimeIntegral.subst_integerMatrix,RationalPrimeValuation.subst_nonzero,
    RationalScalarDeterminantGaussianEmbedding.subst_determinant,subst_weight]
  exact .andI ix (.andI bound.andE₁ (.andI bound.andE₂.andE₁ (.andI bound.andE₂.andE₂ rows)))

#print axioms gram_checks
#print axioms gram_residue_bound

end LeanProofs.IPRA.Analysis.RationalMetricGraph
