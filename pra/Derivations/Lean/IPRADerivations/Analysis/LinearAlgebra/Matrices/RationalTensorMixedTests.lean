import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerDetection

/-! # From mixed moments to tensor power traces

For each fixed right factor only the left moments must be compared.
The degree bound is uniform in the right factor and the metric. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (sameProjectedTraces subst_projectedTrace)
open RationalDivision (rationalEq_of_eq)
open RationalPowerFit (residual_trace length_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A P Q T m N K : PTm n}

def cutDepth (A m : PTm n) := succ (RationalPowerFit.length (commutator A m) (m*m))

ipra_subst cutDepth [RationalPowerFit.subst_length,subst_commutator,PTm.subst_mul]

theorem cutDepth_le (A m : PTm n) :
    Γ ⊢[PRAAx] le (cutDepth A m) (succ (((m*m)*(m*m))*two)) :=
  Order.succ_le_succ (length_le _ _)

theorem sameMoments_refl (A X m N : PTm n) : Γ ⊢[PRAAx] sameMoments A X X m N := by
  unfold sameMoments
  ipra_enter [hi] using [subst_moment]
  exact .eqRefl _

theorem cutTrace_eq (G X : PTm n) (h : Γ ⊢[PRAAx] sameMoments A P Q m N)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N) :
    Γ ⊢[PRAAx] cutTrace G A P X m ≐ cutTrace G A Q X m :=
  residual_trace (tensorMetric G m)
    (sameMoments_mono (commutator_moments h (sameMoments_refl A X m N)) b)

theorem cutPair_traces (G X : PTm n)
    (h : Γ ⊢[PRAAx] mixedTests A T P Q m N K) (b : Γ ⊢[PRAAx] le (cutDepth A m) N) :
    Γ ⊢[PRAAx] sameProjectedTraces (left T m) (cutPair G A P X m) (m*m)
      (left T m) (cutPair G A Q X m) (m*m) K := by
  unfold sameProjectedTraces
  ipra_enter [hj] with [h,b] using [subst_mixedTests,subst_cutDepth,subst_rationalEq,
    subst_projectedTrace,subst_left,subst_cutPair,PTm.subst_mul]
  ipra_scope i sh Δ
  have e := cutTrace_eq (sh G) (sh X) (mixedTests_positive h hj) b
  exact rationalEq_of_eq ((projected_cutPair _ _ _ _ _ _ _).eqTrans
    (e.eqTrans (projected_cutPair _ _ _ _ _ _ _).eqSymm))

#print axioms cutDepth_le
#print axioms sameMoments_refl
#print axioms cutTrace_eq
#print axioms cutPair_traces

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
