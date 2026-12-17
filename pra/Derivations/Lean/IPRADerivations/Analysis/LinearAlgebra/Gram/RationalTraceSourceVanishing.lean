import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedAdjointTerm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceModelSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRowTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePull
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCongruence

/-! # The original product term vanishes at a shared final block

Use the last-column equation in the transported coordinates at the
cut width. Pass to the full width, then read the coupled determinant
on the original product, before the positive transport. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants.TracePair (frameTerm frameTerm_congr)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (scale_symmetric trace_symmetric)
open RationalMetricGraph.Coordinates (chart_symmetric)
open RationalMetricPairing (inverse_image)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (starAdjoint starAdjoint_congr_matEq traceForm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N A X Y g u s h w U V Z : PTm n}

def sourceTerm (T X N g s h d : PTm n) :=
  let M := sourceProducts X N g s h d
  pw N h * frameTerm M (starAdjoint T M (s+one) (s+one) h) N s h

theorem source_term_zero
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s)) (width : Γ ⊢[PRAAx] w ≐ s*h)
    (st : Γ ⊢[PRAAx] symmetric T h) (it : Γ ⊢[PRAAx] integerMatrix T h)
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (u*h))) :
    let p := g*h
    let d := u*h
    let J := traceForm T (lattice N g s h) u h
    let F := inclusions p h w
    let B := sourceColumns Y p h w d
    (Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat U (identityMat h) w h h) d (w+h) h)
      (matMul F (vcatMat V Z w h h) d (w+h) h) d h) →
    (Γ ⊢[PRAAx] sourceTerm T X N g s h d ≐ zero) := by
  intro p d J F B iso last
  let x := coordinates P N g s h
  let y := x.compose Y p h d (s*h)
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have size : Γ ⊢[PRAAx] p ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have sj := chart_symmetric (trace_symmetric g st) (scale_symmetric (natCode N) st)
    (lattice_chart pos dim st hn norm)
  have fr := inclusion_frame P N size total
  have map := inverse_image (inclusions p h (s*h)) (s*h+h) ny
  have row := source_frame_rows pos dim (.eqRefl _) st hn norm
  have other := x.frame_row_transport p iso map row
  unfold B F at last
  ipra_rw [width] at last using [subst_matEq,subst_matMul,subst_sourceColumns,subst_inclusions,subst_vcatMat]
  have vanish := x.shared_adjoint_term y sj hh st it nt fr (x.frame_compose fr map) row other last
  have eq := source_products P pos total hn (pulled_eq dim motion nx ny)
  have b : Γ ⊢[PRAAx] (s+one)*h ≐ s*h+h := by ipra_ring
  have same := matEq_congr (.eqRefl _) (.eqRefl _) b.eqSymm b.eqSymm (matEq_symm eq)
  have term := frameTerm_congr N same (starAdjoint_congr_matEq T same)
  exact (congrMul (.eqRefl _) (term.eqTrans vanish)).eqTrans (mul_zero _)

#print axioms source_term_zero

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
