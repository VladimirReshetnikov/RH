import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceClearedIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIndex

/-! # Frame volume with a rational last coordinate

Only the product after scaling its last h rows by N must be integral.
Keep N^h on the volume side throughout the calculation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open PairedDiscriminants (magnitude subst_magnitude)
open PairedDiscriminants.TracePair (productMinor)
open RationalAbsoluteProduct (abs_mul abs_congr)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (blockDiagMat vcatMat determinant_blockDiag_id_left)
open RationalBlockTriangular (matMul_vcat_left)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq
  rationalEq_multiply_congr rationalEq_refl)
open RationalBlockTriangular (zeroMat)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (head)
open RationalGramFactors (disc)
open RationalPositiveDefiniteInverse (ratInv)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d t F G J C N Y : PTm n}

theorem product_measure (x : Coordinates n)
    (im : Γ ⊢[PRAAx] integerMatrix (x.products Y N h (t*h) d) (t*h+h)) :
    let r := t*h
    let q := r+h
    let V := matMul (vcatMat x.constraint x.negPart r h d) Y q d q
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw N h)) (scalarAbs (determinant V q)))
      (natCode (productMinor (x.products Y N h r d) t h)) := by
  intro r q V
  let M := x.products Y N h r d
  let B := x.unscaled Y h r d
  let S := blockDiagMat (identityMat r) (border N h) r h
  have scale := rationalEq_trans (abs_congr (determinant_blockDiag_id_left (Γ := Γ) (border N h) r h))
    (border_abs N h)
  have split := rationalEq_trans (determinant_congr_matEq _ _ _ (x.products_scale (Γ := Γ) Y N h r d))
    (determinant_matMul S B q)
  have base := rationalEq_trans (abs_congr (determinant_congr_matEq _ _ q
    (matMul_vcat_left (Γ := Γ) x.constraint x.negPart Y r h d q))) (stack_sign _ _ r h)
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ q := by unfold q r; ipra_ring
  have eq : Γ ⊢[PRAAx] productMinor M t h ≐ magnitude (determinant M q) := by
    unfold productMinor
    ipra_congr (magnitude (var 0) : PTm 1) with [determinant_congr (.eqRefl M) dim] using [subst_magnitude]
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_symm scale) base) ?_
  exact rationalEq_trans (rationalEq_symm (rationalEq_trans (abs_congr split) (abs_mul _ _)))
    (rationalEq_trans (abs_integer _ (determinant_denominator_one M q im))
      (rationalEq_of_eq (natCode_congr eq.eqSymm)))

theorem cleared_volume (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let r := t*h
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let S := x.targetRows z p h d r
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerMatrix M (r+h)) →
    (Γ ⊢[PRAAx] nonzero (determinant S d) ⋏
      rationalEq (multiply (natCode (pw N h)) (scalarAbs (determinant S d)))
        (multiply (natCode (productMinor M t h)) (scalarAbs (determinant (x.chart p h d r) d)))) := by
  intro r z Y M S gram prod im
  have tail := x.pulled_tail dim (x.chart_nonzero dim gram nzG) (isometry_nonzero nzG iso)
  have vol := x.chart_volume z dim (x.compose_nonzero dim gram nzG iso) tail.andE₁ tail.andE₂ prod
  have comp := x.chart_compose (Γ := Γ) F p h d (t*h)
  ipra_rw [← dim] at comp using [subst_matEq,subst_matMul]
  refine .andI vol.andE₁ (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) vol.andE₂) ?_)
  refine rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)
    (rationalEq_multiply_congr (x.product_measure im) ?_)
  exact rationalEq_trans (abs_congr (determinant_congr_matEq _ _ d comp))
    (chart_isometry_volume _ nzG iso)

theorem product_index (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let r := t*h
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let a := r+r
    let b := p+h
    let H := blockDiagMat J C p h
    let R := x.system z r r d
    let V := head R a d
    let X := liftImage (x.exchangeWith z p h d) R a b d
    let I := sectionDet R a d
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerMatrix M (r+h)) →
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ nonzero I ⋏
      indexEquation (multiply (natCode (pw N h)) I) (disc H X b b) (determinant G d) (productMinor M t h)) := by
  intro r z Y M a b H R V X I nh gram prod im
  have vol := x.cleared_volume dim nzG iso gram prod im
  have size := dim.eqTrans (add_comm b a)
  have lift := lift_volume size (x.frame_balance gram iso) vol.andE₁ nh
  ipra_rcases lift as ⟨iv,ker,inv,ni,split,discEq⟩
  exact .andI iv (.andI ker (.andI inv (.andI ni
    (cleared_index discEq split vol.andE₂ (x.ambient_volume dim gram)))))

#print axioms product_index
#print axioms product_measure
#print axioms cleared_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
