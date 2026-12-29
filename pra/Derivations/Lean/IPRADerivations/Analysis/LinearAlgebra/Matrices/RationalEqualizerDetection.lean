import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutatorProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerFit

/-! # Testing every power trace with a single tensor trace

Project X onto the span of a sufficiently long initial segment of
the powers of A. The projection has the same tensor trace on the
commutant as X. If that trace is nonpositive, the projection vanishes.
The segment can include any requested exponent, even when X is
neither self-adjoint nor known to commute with A. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (rationalLE rationalLE_congr)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalCyclicAction (power power_succ power_zero)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_zero)
open RationalMetricTraceInequalities (selfAdjoint)
open RationalPositiveDefiniteEquivalence (positivePivots_ratInv)
open RationalPositiveDefiniteInverse (ratInv_symmetric)
open RationalPowerFit (fit fit_moments fit_selfAdjoint residual_trace)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A X Y m N k : PTm n}

def detector (G A X m : PTm n) :=
  let d := m*m
  matTrace (matMul (pair X X m) (equalizer G A m) d d d) d

ipra_subst detector [subst_matTrace,subst_matMul,subst_equalizer,subst_pair,PTm.subst_mul]

theorem sameMoments_mono (h : Γ ⊢[PRAAx] sameMoments A X Y m N) (b : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] sameMoments A X Y m k := by
  unfold sameMoments
  ipra_enter [hi] with [h,b] using [subst_moment,subst_sameMoments]
  exact sameMoments_at h (lt_of_lt_of_le hi b)

theorem detector_congr (G : PTm n) (h : Γ ⊢[PRAAx] sameMoments A X Y m N)
    (b : Γ ⊢[PRAAx] le (succ (RationalPowerFit.length (commutator A m) (m*m))) N) :
    Γ ⊢[PRAAx] detector G A X m ≐ detector G A Y m :=
  residual_trace (tensorMetric G m) (sameMoments_mono (commutator_moments h h) b)

theorem fit_zero_of_detector_nonpos
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (h : Γ ⊢[PRAAx] rationalLE (detector G A X m) scalarZero)
    (b : Γ ⊢[PRAAx] le (succ (RationalPowerFit.length (commutator A m) (m*m))) N) :
    Γ ⊢[PRAAx] matEq (fit false G A X m N) (zeroMat m m) m m := by
  have q := detector_congr G (fit_moments X N gs gp ha) b
  exact zero_of_equalizer_trace gs gp
    (ratInv_symmetric _ _ gs (symmetric_positive_nonzero _ _ gs gp))
    (positivePivots_ratInv _ _ gs gp) (equalizer_projector gs gp ha)
    (fit_selfAdjoint false X N ha) (agrees_fit G X N (equalizer_agrees gs gp ha))
    (equalizer_identity G A m) (rationalLE_congr q.eqSymm (.eqRefl _) h)

theorem moment_zero_of_detector_nonpos (i : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (h : Γ ⊢[PRAAx] rationalLE (detector G A X m) scalarZero) :
    Γ ⊢[PRAAx] moment A X m i ≐ scalarZero := by
  let L := RationalPowerFit.length (commutator A m) (m*m)
  have e := sameMoments_at (fit_moments X (succ (i+L)) gs gp ha)
    (Order.lt_succ_of_le (le_add_right i L))
  have z := fit_zero_of_detector_nonpos gs gp ha h (Order.succ_le_succ (le_add_left L i))
  have v := matEq_trans (matMul_congr_left (power A m i) m m m z) (matMul_zero_left _ _ _ _)
  exact e.eqSymm.eqTrans ((matTrace_congr_matEq v).eqTrans (matTrace_zero m))

theorem trace_zero_of_detector_nonpos
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (h : Γ ⊢[PRAAx] rationalLE (detector G A X m) scalarZero) :
    Γ ⊢[PRAAx] matTrace (matMul X A m m m) m ≐ scalarZero := by
  have a : Γ ⊢[PRAAx] matEq (power A m one) A m m := by
    ipra_rw [power_succ,power_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_right _ _ _
  exact (matTrace_congr_matEq (matMul_congr_right X m m m a)).eqSymm.eqTrans
    (moment_zero_of_detector_nonpos one gs gp ha h)

#print axioms detector_congr
#print axioms fit_zero_of_detector_nonpos
#print axioms moment_zero_of_detector_nonpos
#print axioms trace_zero_of_detector_nonpos

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
