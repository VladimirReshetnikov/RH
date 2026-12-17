import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedSubframe

/-! # The two minor conventions on a reduced frame

Any matrix representing the retained product has nonzero determinant.
Its product minor includes the scale and its frame minor removes it. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (subframe minorBlock nonzero_of_magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B X V p h d t k A C Y N G W : PTm n}

theorem reduced_minors (x : Coordinates n)
    (frame : Γ ⊢[PRAAx] x.frame F p h (t*h+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (vcatMat A (identityMat k) (t*h) k k) (zeroMat h k) (t*h+k) h k) d (t*h+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (t*h+k) h k) d (t*h+k+h) k) d k)
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) (t*h+k) h h) d (t*h+k+h) h)
      (matMul F (vcatMat X V (t*h+k) h h) d (t*h+k+h) h) d h)
    (im : Γ ⊢[PRAAx] integerMatrix (x.products B N h (t*h+k) d) (t*h+k+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G V h h) G h h)
    (hn : Γ ⊢[PRAAx] le one N) :
    let M := x.products B N h (t*h+k) d
    let D := determinant (minorBlock M (t*h) k h) (t*h)
    (Γ ⊢[PRAAx] nonzero D) →
    (Γ ⊢[PRAAx] matEq W (subframe M (t*h) k h) (t*h+h) (t*h+h)) →
    (Γ ⊢[PRAAx] nonzero (determinant W (t*h+h)) ⋏
      productMinor W t h ≐ pw N h*magnitude D ⋏ frameMinor W N t h ≐ magnitude D) := by
  intro M D lead rep
  have mag := x.shared_minor frame tail last im nz iso
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have actual : Γ ⊢[PRAAx] magnitude (determinant W (t*h+h)) ≐ magnitude D*pw N h := by
    refine Prf.eqTrans ?_ mag
    ipra_congr (magnitude (var 0) : PTm 1) with [determinant_code_eq rep] using [subst_magnitude]
  have full : Γ ⊢[PRAAx] productMinor W t h ≐ pw N h*magnitude D := by
    unfold productMinor
    refine Prf.eqTrans ?_ (actual.eqTrans (mul_comm _ _))
    ipra_congr (magnitude (var 0) : PTm 1) with [determinant_congr (.eqRefl W) dim]
      using [subst_magnitude]
  exact .andI (nonzero_of_magnitude hn lead actual) (.andI full
    (Division.quo_eq_mul (Common.pos_of_one_le (pw_one_le hn h)) full))

#print axioms reduced_minors

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
