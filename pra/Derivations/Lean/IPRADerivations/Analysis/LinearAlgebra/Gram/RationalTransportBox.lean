import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryBox
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRepeatedMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportEquivalence

/-! # An exhaustive box for principal equivalence of local points

Take the same common denominator for all witnesses for the pair.
The trace of the repeated metric is Uw, so a box of radius dUw
contains a representative of every witness. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open RationalMatrixDenominator (pointDen subst_pointDen point_den_positive)
open RationalMatrixSearch (candidate subst_candidate count subst_count address address_lt)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalProjectedEnergy (block_trace)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (block_unit_dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trials (L : PTm 2) (U h D w t u : PTm n) :=
  let m := U*h
  count m m (pointDen L m D t u * (U*w))

def proposed (L : PTm 2) (U h D w t u k : PTm n) :=
  let m := U*h
  let d := pointDen L m D t u
  candidate d m m (d*(U*w)) k

ipra_subst trials [subst_count,subst_pointDen]
ipra_subst proposed [subst_candidate,subst_pointDen]

variable {L : PTm 2} {E a H U h D K w t u γ : PTm n}

theorem trial_of_sends
    (metric : Γ ⊢[PRAAx] unitDual H h) (tr : Γ ⊢[PRAAx] matTrace H h ≐ natCode w)
    (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t) (vu : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    let m := U*h
    let d := pointDen L m D t u
    let k := address γ d m m (d*(U*w))
    Γ ⊢[PRAAx] lt k (trials L U h D w t u) ⋏
      sends L E a H U h D K (proposed L U h D w t u k) t u := by
  have z := sends_denominator vt vu f
  have fit := isometry_candidate (point_den_positive L (U*h) D t u)
    (block_unit_dual U metric) (block_trace H U h w tr) f.andE₁.andE₂ z
  exact .andI (address_lt _ _ _ _ _) (sends_congr fit f)

#print axioms subst_trials
#print axioms subst_proposed
#print axioms trial_of_sends

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
