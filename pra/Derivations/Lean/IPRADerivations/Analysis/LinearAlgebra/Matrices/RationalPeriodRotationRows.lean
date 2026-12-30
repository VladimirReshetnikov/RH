import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodApproximation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodResidual

/-! # Rotation tests from unprojected period rows

At each rotation, approximate a pair of rows by combinations
of period rows. The projection and its entry bound can be
chosen once, independently of the rotations and quadrature. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open RationalInnerInverse (kernel subst_kernel)
open RationalMatrixAlgebra (matMul smallEntries subst_matMul subst_smallEntries)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P D t R Z : PTm 2}
  {J b k j N M x A B E H T : PTm n}

def rowApproximations (P D t R Z : PTm 2) (J b k j N M x A E T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let z := inst2 t (var 0) (Syn.shift x)
    let rows := inst2 R (var 0) (Syn.shift x)
    let Y := inst2 Z (var 0) (Syn.shift x)
    let W := matMul rows (Syn.shift J) (one*two) (Syn.shift b) (Syn.shift k)
    smallEntries (matSub Y W (one*two) (Syn.shift k)) (one*two) (Syn.shift k)
      (Syn.shift E) (Syn.shift T) ⋏
    distanceBounded (sum (qmul P D) (Syn.shift M) z)
      (pairedValue (samples Y (Syn.shift J) (one*two) (Syn.shift b) (Syn.shift k)) zero (Syn.shift j))
      (Syn.shift A) (Syn.shift T))

ipra_subst rowApproximations [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matMul,subst_matSub,
  subst_smallEntries,subst_distanceBounded,subst_sum,subst_pairedValue,subst_samples,
  PTm.subst_mul,InductTactics.subst_two]

theorem period_errors_of_rows (ht : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] lt j k)
    (hk : Γ ⊢[PRAAx] smallEntries (kernel J b k) k k H one)
    (room : Γ ⊢[PRAAx] le (A+two*(k*(E*H))) B)
    (h : Γ ⊢[PRAAx] rowApproximations P D t R Z J b k j N M x A E T) :
    Γ ⊢[PRAAx] periodErrors P D t R J b k j N M x B T := by
  unfold periodErrors
  ipra_enter [hi] with [ht,hj,hk,room] using [subst_kernel,subst_smallEntries,PTm.subst_add,
    PTm.subst_mul,InductTactics.subst_two,subst_distanceBounded,subst_sum,subst_inst2,
    subst_pairedValue,subst_matMul]
  have row := h.allOpen.wk.impE hi
  exact distance_radius_mono_same ht room
    (period_fit ht hk (le_refl one) hj row.andE₁ row.andE₂)

#print axioms period_errors_of_rows

end LeanProofs.IPRA.Analysis.RationalColumnPeak
