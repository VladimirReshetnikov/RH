import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeFactor
import IPRADerivations.Core.BinderTactics

/-! Reassemble both exact signed derivative branches into the
original finite suffix. The relative series is bounded separately
from the sum of the finite Gaussian observation errors. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerDecayMesh (subst_observation)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open TerminalVacuumJacobiDerivativeRows (derivativeBody derivativeData derivative_body_at subst_derivativeData)
open TerminalVacuumJacobiOrigin (odd)
open TerminalVacuumJacobiSigmaAngularRows (angularBody body_at relative_tail)
open TerminalVacuumJacobiSigmaDerivativeFactor (commonFactor piValue relative rowError tail_at)
open TerminalVacuumJacobiSigmaRadialFactor (leading)
open TerminalVacuumJacobiSigmaRelativeTail (body input subst_input row_at)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_compile_add qsum_compile_mul_left qsum_read_add qsum_read_mul_left qsum_read_shift
  qsum_distance_add_same qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one
local notation "Fpos" => body (angularBody false)
local notation "Fneg" => body (angularBody true)

def actualData (p q c e H h : PTm n) := derivativeData p q two c e H h Z1 Z0
def actualTail (p q c e H h K : PTm n) := sum (shiftBody derivativeBody) K (actualData p q c e H h)
def relativeTail (p q c e K : PTm n) := qadd (sum Fpos K (input q c e p)) (sum Fneg K (input q c e p))

namespace LocalSubst
ipra_subst leading [TerminalVacuumJacobiOrigin.subst_time,TerminalVacuumJacobiOrigin.subst_timeDenominator]
ipra_subst piValue [GaussianPositiveRationalLogarithm.fraction,TerminalVacuumJacobiSnapshotWindow.subst_piNumerator,
  TerminalVacuumJacobiSnapshotWindow.subst_piDenominator]
ipra_subst commonFactor
ipra_subst rowError [TerminalVacuumJacobiOrigin.subst_odd]
end LocalSubst
ipra_subst actualData [ZT.subst_ofNat,two,one]

/-- The actual shifted derivative row is close to the common
factor times the two relative rows. A tail index cutoff gives one
uniform absolute error for this finite comparison. -/
private theorem tail_row (p q c e H h K k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (hk : Γ ⊢[PRAAx] lt k K) :
    let x := input q c e p
    let C := commonFactor q c e H h
    Γ ⊢[PRAAx] distanceBounded (inst2 (shiftBody derivativeBody) k (actualData p q c e H h))
      (inst2 (multiplyBody (pairAddBody Fpos Fneg)) k (pairT C (pairT x x)))
      (two*rowError K) (unit q) := by
  intro x C
  let A := actualData p q c e H h
  have hq := unit_positive (Γ := Γ) q
  have original := qsum_read_shift (Γ := Γ) derivativeBody k A (derivative_body_at p q two c e H h (succ k) Z1 Z0)
  have model (back : Bool) :
      Γ ⊢[PRAAx] inst2 (body (angularBody back)) k x ≐ relative back p q c e k := by
    simpa only [x,relative,body_at] using row_at (Γ := Γ) (angularBody back) q c e p k
  have paired := qsum_read_add Fpos Fneg k x x (model false) (model true)
  have modelPair := (qsum_read_mul_left (pairAddBody Fpos Fneg) C k (pairT x x) paired).eqTrans
    (qmul_add C (relative false p q c e k) (relative true p q c e k))
  have near := qsum_distance_add_same hq
    (tail_at false p q c e H h k he hc hp) (tail_at true p q c e H h k he hc hp)
  have size : Γ ⊢[PRAAx] le (rowError (succ k)+rowError (succ k)) (two*rowError K) := by
    unfold rowError odd
    ipra_le 448*sl hk
  exact distance_congr original.eqSymm modelPair.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hq hq (mul_le_mul_right _ size) near)

/-- Both original signed derivative tails fit the same fixed
leading sample with total finite error linear in the cutoff
times the largest original frequency. -/
theorem comparison (p q c e H h K : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c) (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] distanceBounded (actualTail p q c e H h K)
      (qmul (commonFactor q c e H h) (relativeTail p q c e K))
      (K*(two*rowError K)) (unit q) := by
  let x := input q c e p
  let C := commonFactor q c e H h
  let g := pairAddBody Fpos Fneg
  let A := actualData p q c e H h
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      distanceBounded (inst2 (shiftBody derivativeBody) (var 0) (Syn.shift A))
        (inst2 (multiplyBody g) (var 0) (Syn.shift (pairT C (pairT x x))))
        (Syn.shift (two*rowError K)) (Syn.shift (unit q))) := by
    ipra_enter [hk] with [he,hc,hp] using [A,C,x,subst_input,subst_actualData,LocalSubst.subst_commonFactor,
      LocalSubst.subst_rowError,subst_unit]
    let sh := fun (w : PTm n) => Syn.shift w
    exact tail_row (sh p) (sh q) (sh c) (sh e) (sh H) (sh h) (sh K) (var 0) he hc hp hk
  have near := qsum_distance_bounded (shiftBody derivativeBody) (multiplyBody g) K A (pairT C (pairT x x))
    (two*rowError K) (unit q) (unit_positive q) rows
  have read := qsum_compile_mul_left (Γ := Γ) C g K (pairT x x)
    (qsum_compile_add Fpos Fneg K x x (.eqRefl _) (.eqRefl _))
  exact distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) near

/-- The signed relative tails together spend less than half of
the common leading radial factor. -/
theorem relative_bound (p q c e K : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c) (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] bounded (relativeTail p q c e K) (num 16) (num 35) := by
  have pair := bounded_sum_same (by ipra_le!) (relative_tail false p q c e K he hc hp)
    (relative_tail true p q c e K he hc hp)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) pair

#print axioms comparison
#print axioms relative_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeTail
