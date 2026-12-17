import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartPairRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProductRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceInclusionFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

/-! # The pairing rows of the standard trace lattice

The product rows already include the factor N on the last block.
Only the trace metric and a sign on this block remain to be applied. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockPartitions (upper lower bot)
open RationalBlockTriangular (matNeg matNeg_congr_matEq zeroMat matMul_zero_right
  matMul_blockDiag_vcat matEq_vcatMat)
open RationalBorderMetric (pairRows)
open RationalBorderScale (border)
open RationalKernelProduct (scalar_rows)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (blockMetric traceForm)
open RationalSymmetricFactorization (symmetric)
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r g u s T P N : PTm n}

namespace RationalMetricGraph.Coordinates

def pairingWeight (T s h : PTm n) :=
  blockDiagMat (blockMetric T s h) (matNeg T h h) (s*h) h

theorem weight_product_rows (x : Coordinates n) (T s N h d : PTm n) :
    let r := s*h
    let y := x.weighted T s h d
    let C := scaleMat (natCode N) T h h
    Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) (x.productRows N h r d) (r+h) (r+h) d)
      (matNeg (y.negativeRows C h d r) (r+h) d) (r+h) d := by
  intro r y C
  let B := matMul (border N h) x.negPart h h d
  let D := pairingWeight T s h
  let U := vcatMat x.constraint (matNeg B h d) r h d
  have sign := matMul_neg_right (Γ := Γ) D U (r+h) (r+h) d
  have blocks := matMul_blockDiag_vcat (Γ := Γ) (blockMetric T s h) (matNeg T h h)
    x.constraint (matNeg B h d) r h d
  have move := matEq_trans (matMul_congr_right T h h d (scalar_rows (Γ := Γ) N x.negPart d h))
    (matEq_trans (scaleMat_mul_left (natCode N) T x.negPart h h d)
      (matEq_symm (scaleMat_mul_right (natCode N) T x.negPart h h d)))
  have last := matEq_trans (neg_product T B h h d) move
  exact matEq_trans sign (matNeg_congr_matEq (matEq_trans blocks
    (matEq_vcatMat (matEq_refl y.constraint r d) last)))

theorem weighted_pair_rows (x : Coordinates n) {J G F : PTm n}
    (fr : Γ ⊢[PRAAx] x.frame F p h (s*h) d)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual F (s*h) d (s*h+h)) (upper (s*h) h) (s*h) (s*h+h))
    (split : Γ ⊢[PRAAx] (x.weighted T s h d).split (x.weighted T s h d) J
      (scaleMat (natCode N) T h h) G p h d (s*h)) :
    let r := s*h
    Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows G F d (r+h)) (r+h) d := by
  intro r
  let y := x.weighted T s h d
  have z := matEq_trans (matMul_assoc (blockMetric T s h) x.constraint F r r d (r+h))
    (matEq_trans (matMul_congr_right (blockMetric T s h) r r (r+h) fr.andE₂.andE₁)
      (matMul_zero_right r r (r+h) (blockMetric T s h)))
  have wf : Γ ⊢[PRAAx] y.frame F p h r d := .andI fr.andE₁ (.andI z fr.andE₂.andE₂)
  have read := (x.chart_tail fr dual).andE₂
  exact matEq_trans (x.weight_product_rows T s N h d) (matEq_symm (y.chart_pair_rows split wf read))

#print axioms weighted_pair_rows
#print axioms weight_product_rows

end RationalMetricGraph.Coordinates

namespace RationalIntegralPlane

open RationalMetricGraph.Coordinates (pairingWeight)

theorem inclusion_dual (A : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    Γ ⊢[PRAAx] matEq (matMul (rows A p h r).dual (inclusions p h r) r d (r+h))
      (upper r h) r (r+h) := by
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  let S := inclusions p h r
  let L := vcatMat (zeroMat p (r+h)) (lower r h) p h (r+h)
  let R := vcatMat (zeroMat r (r+h)) (upper r h) r r (r+h)
  refine matEq_trans (matMul_assoc (lower r r) (lower (p+h) (r+r)) S r (r+r) _ (r+h)) ?_
  exact matEq_trans (matMul_congr_right _ _ _ _ (bot L R (p+h) (r+r) (r+h))) (bot _ _ r r (r+h))

theorem lattice_frame_rows (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let d := u*h
    let r := s*h
    let x := coordinates P N g s h
    let J := traceForm T (lattice N g s h) u h
    let F := inclusions (g*h) h r
    Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d := by
  intro d r x J F
  let y := x.weighted T s h d
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have width : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [size]; ipra_ring
  have fr := inclusion_frame P N width dim
  have dual := inclusion_dual (middleChange P N (monus g one*h) h) dim
  exact x.weighted_pair_rows fr dual (y.of_model (lattice_chart pos size st hn norm))

open RationalBlockMatrices (subst_vcatMat subst_hcatMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (subst_zeroMat subst_matNeg)

def planeProducts (A N p h r d : PTm n) := (rows A p h r).productRows N h r d
def planePairing (J p h r d : PTm n) := pairRows J (inclusions p h r) d (r+h)

ipra_subst planeProducts [RationalMetricGraph.Coordinates.productRows,rows,extend,
  subst_matMul,subst_hcatMat,subst_zeroMat,subst_lower,subst_upper,subst_vcatMat,subst_matNeg,
  RationalBorderScale.subst_border]
ipra_subst planePairing [pairRows,inclusions,subst_matMul,GaussianRationalRowIndependence.subst_transpose,
  subst_vcatMat,subst_zeroMat,subst_lower,subst_upper]

private theorem move_width {A H J w : PTm n} (width : Γ ⊢[PRAAx] r ≐ w)
    (eq : Γ ⊢[PRAAx] matEq (matMul H ((rows A p h w).productRows N h w d) (w+h) (w+h) d)
      (pairRows J (inclusions p h w) d (w+h)) (w+h) d) :
    Γ ⊢[PRAAx] matEq (matMul H ((rows A p h r).productRows N h r d) (r+h) (r+h) d)
      (pairRows J (inclusions p h r) d (r+h)) (r+h) d := by
  change Γ ⊢[PRAAx] matEq (matMul H (planeProducts A N p h r d) (r+h) (r+h) d)
    (planePairing J p h r d) (r+h) d
  ipra_rw [width] using [subst_matEq,subst_matMul,subst_planeProducts,subst_planePairing]
  exact eq

theorem source_frame_rows (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (width : Γ ⊢[PRAAx] r ≐ s*h)
    (st : Γ ⊢[PRAAx] symmetric T h) (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let d := u*h
    let x := rows (middleChange P N (monus g one*h) h) (g*h) h r
    let J := traceForm T (lattice N g s h) u h
    let F := inclusions (g*h) h r
    Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h) (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d := by
  exact move_width width (lattice_frame_rows pos size st hn norm)

#print axioms source_frame_rows
#print axioms inclusion_dual
#print axioms lattice_frame_rows

end RationalIntegralPlane

end LeanProofs.IPRA.Analysis
