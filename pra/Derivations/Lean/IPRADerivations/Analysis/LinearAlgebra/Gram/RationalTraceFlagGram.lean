import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualGramKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagLast

/-! # Equality of the two leading Gram matrices at every flag position

Move an arbitrary common family to the last position without changing
either leading coefficient. The trace form there reads just these
coefficients. Neither one has to be an identity or even square. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matNeg_congr_matEq zeroMat)
open RationalBorderMetric (shared_final_gram)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (scale_symmetric scale_positive)
open RationalMetricPairing (pairing_isometry zero_of_equal_gram)
open RationalStarAlgebraTraceForm (traceForm blockMetric)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalTailSystem (occurs subst_occurs comparisons_from climb occurrence_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X p d s j h C D m : PTm n}

theorem occurrence_at_last (small : Γ ⊢[PRAAx] le j s)
    (tests : Γ ⊢[PRAAx] flagComparisons X p d s h) :
    let F := inclusions p h (s*h)
    let G := matMul X F d d (s*h+h)
    (Γ ⊢[PRAAx] occurs G F C D d (j*h) h m) →
    (Γ ⊢[PRAAx] occurs G F C D d (s*h) h m) := by
  intro F G start
  have width : Γ ⊢[PRAAx] j*h+monus s j*h ≐ s*h :=
    Prf.eqTrans (by ipra_ring : Γ ⊢[PRAAx] j*h+monus s j*h ≐ (j+monus s j)*h)
      (congrMul (eq_add_of_le small).eqSymm (.eqRefl h))
  have last := climb (comparisons_from tests small) start (le_refl _)
  ipra_rw [width] at last using [subst_occurs]
  exact last

theorem occurrence_gram {g u A N T P Y : PTm n}
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (small : Γ ⊢[PRAAx] le j s)
    (tests : Γ ⊢[PRAAx] flagComparisons X (g*h) (u*h) s h) :
    let p := g*h
    let d := u*h
    let r := s*h
    let F := inclusions p h r
    let J := traceForm T (lattice N g s h) u h
    let K := scaleMat (natCode N) T h h
    (Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d) →
    (Γ ⊢[PRAAx] occurs (matMul X F d d (r+h)) F C D d (j*h) h m) →
    (Γ ⊢[PRAAx] matEq (metricGram K D h m) (metricGram K C h m) m m) := by
  intro p d r F J K iso start
  have last := occurrence_columns (occurrence_at_last small tests start)
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have part : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have size : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have fix : Γ ⊢[PRAAx] matEq (matMul (positiveAction A N g s h) F d d (r+h)) F d (r+h) :=
    extension_fixes _ _ size
  have moved := fixed_action fix last
  rw [← motion] at moved
  let x := coordinates P N g s h
  have fr := inclusion_frame P N part size
  have row := source_frame_rows pos dim (.eqRefl _) st hn norm
  have gram := matEq_trans (x.product_pairing F row)
    (matNeg_congr_matEq (x.weighted_self (blockMetric T s h) T N fr))
  have back := matEq_trans (matEq_symm (pairing_isometry J J Y F F d d (r+h) iso)) gram
  exact shared_final_gram gram back moved

theorem occurrence_zero_iff {g u A N T P Y : PTm n}
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (small : Γ ⊢[PRAAx] le j s)
    (tests : Γ ⊢[PRAAx] flagComparisons X (g*h) (u*h) s h) :
    let p := g*h
    let d := u*h
    let r := s*h
    let F := inclusions p h r
    let J := traceForm T (lattice N g s h) u h
    (Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d) →
    (Γ ⊢[PRAAx] occurs (matMul X F d d (r+h)) F C D d (j*h) h m) →
    (Γ ⊢[PRAAx] Fm.iff (matEq C (zeroMat h m) h m) (matEq D (zeroMat h m) h m)) := by
  intro p d r F J iso start
  have eq := occurrence_gram pos hn dim st norm motion small tests iso start
  have sk := scale_symmetric (natCode N) st
  have pk := scale_positive hn st pt
  exact .andI (.impI (zero_of_equal_gram sk.wk pk.wk eq.wk Prf.hyp0))
    (.impI (zero_of_equal_gram sk.wk pk.wk (matEq_symm eq.wk) Prf.hyp0))

#print axioms occurrence_zero_iff
#print axioms occurrence_at_last
#print axioms occurrence_gram

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
