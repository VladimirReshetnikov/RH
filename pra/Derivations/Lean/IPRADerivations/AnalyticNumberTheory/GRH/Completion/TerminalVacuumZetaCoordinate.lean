import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanUnit

/-! The numerator of the original coordinate along the power of
zeta uses the relative cyclotomic trace of the shifted polynomial.
At each power, the shift by the conjugate basis power is reduced to a
nonnegative exponent in the same period. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumZetaCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open TerminalVacuumRamanujanMobius (trace)
open TerminalVacuumRamanujanSchedule (phase)
open TerminalVacuumRamanujanTrace (part)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (P k i : PTm n) := monus (i+P) k

def data (P k x : PTm n) := pairT (pairT P k) x

def arithmetic (P k i : PTm n) :=
  qsub (naturalPoint (part true P (exponent P k i))) (naturalPoint (part false P (exponent P k i)))

def sampled (P a k i t : PTm n) := trace (phase P t) P (a*exponent P k i)

def exactBody (f : PTm 2) : PTm 2 :=
  qmul (inst2 f (var 0) (sndT (var 1)))
    (arithmetic (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))

def sampledBody (f : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let P := fstT (fstT x)
  let k := sndT (fstT x)
  let p := sndT (var 1)
  qmul (inst2 f (var 0) (sndT x)) (sampled P (fstT p) k (var 0) (sndT p))

def numerator (f : PTm 2) (P k N x : PTm n) := sum (exactBody f) N (data P k x)

def observedNumeratorAtUnit (f : PTm 2) (P a k N x t : PTm n) :=
  sum (sampledBody f) N (pairT (data P k x) (pairT a t))

def observedNumerator (f : PTm 2) (P k N x t : PTm n) :=
  observedNumeratorAtUnit f P one k N x t

def coordinate (f : PTm 2) (P k N x : PTm n) :=
  qmul (qnegative (radiusPoint one P)) (numerator f P k N x)

def observedCoordinateAtUnit (f : PTm 2) (P a k N x t : PTm n) :=
  qmul (qnegative (radiusPoint one P)) (observedNumeratorAtUnit f P a k N x t)

def observedCoordinate (f : PTm 2) (P k N x t : PTm n) :=
  qmul (qnegative (radiusPoint one P)) (observedNumerator f P k N x t)

ipra_subst exponent
ipra_subst data
ipra_subst arithmetic [subst_exponent,TerminalVacuumRamanujanTrace.subst_part]
ipra_subst trace [TerminalVacuumRamanujanMobius.subst_data,GaussianRationalFiniteSum.subst_sum]
ipra_subst sampled [subst_trace,subst_exponent,TerminalVacuumRamanujanSchedule.subst_phase]

/-- Adding one period converts the exponent of the conjugated power
into a nonnegative exponent before evaluating its trace. -/
theorem exponent_read (P k i : PTm n) (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] exponent P k i+k ≐ i+P :=
  (add_comm _ _).eqTrans (eq_add_of_le (le_trans hk (le_add_left _ _))).eqSymm

private theorem exact_at (f : PTm 2) (P k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody f) i (data P k x) ≐ qmul (inst2 f i x) (arithmetic P k i) := by
  ipra_eval [exactBody,data,subst_arithmetic]
  exact qmul_congr (congrInst2 f (.eqRefl i) (snd_pair (pairT P k) x)) (.eqRefl _)

private theorem sampled_at (f : PTm 2) (P a k x i t : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampledBody f) i (pairT (data P k x) (pairT a t)) ≐
      qmul (inst2 f i x) (sampled P a k i t) := by
  ipra_eval [sampledBody,data,subst_sampled]
  have source := (congrSnd (fst_pair (Γ := Γ) (data P k x) (pairT a t))).eqTrans (snd_pair (pairT P k) x)
  exact qmul_congr (congrInst2 f (.eqRefl i) source) (.eqRefl _)

/-- Observing every shifted trace at the same computed precision
pays only the coefficient radius times the length of the polynomial. -/
theorem numerator_distance_at_unit (f : PTm 2) (P a k N x A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (action : Γ ⊢[PRAAx] gcd P a ≐ one)
    (cap : Γ ⊢[PRAAx] summandsBounded f N x A one) :
    Γ ⊢[PRAAx] distanceBounded (observedNumeratorAtUnit f P a k N x t) (numerator f P k N x) (N*A) (unit t) := by
  have shifted := Gcd.shift_coprime action
  ipra_qsum_dist A (unit t) [hi] with [hP,cap] using [observedNumeratorAtUnit,numerator,subst_data,
    subst_summandsBounded,GaussianCoefficientNameBounds.subst_unit,one]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (S N) :: Γ.map Fm.shift
  have weight := summand_bound_at f (S N) (S x) (S A) one i cap hi
  have traceError : Δ ⊢[PRAAx] distanceBounded (sampled (S P) (S a) (S k) i (S t))
      (arithmetic (S P) (S k) i) one (unit (S t)) :=
    TerminalVacuumRamanujanUnit.observed_at_unit (S P) (S a) (exponent (S P) (S k) i) (S t) hP shifted.wk
  exact distance_congr (sampled_at f (S P) (S a) (S k) (S x) i (S t)).eqSymm
    (exact_at f (S P) (S k) (S x) i).eqSymm (Common.mul_one_right (S A)) (.eqRefl _)
    (distance_mul_left_one (unit_positive (S t)) weight traceError)

private theorem canonical_unit (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] gcd P one ≐ one := by
  have pos := Common.pos_of_one_le hP
  exact DiophantineNumberTheory.Coprime.eq_one_of_dvd_one (Foundations.ChineseRemainder.gcd_pos pos)
    (DiophantineNumberTheory.Coprime.gcd_dvd' (b := one) pos).andE₂

theorem numerator_distance (f : PTm 2) (P k N x A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] summandsBounded f N x A one) :
    Γ ⊢[PRAAx] distanceBounded (observedNumerator f P k N x t) (numerator f P k N x) (N*A) (unit t) :=
  numerator_distance_at_unit f P one k N x A t hP (canonical_unit P hP) cap

/-- The coordinate retains the original negative reciprocal of the
conductor for any fixed coprime primitive-root phase convention. -/
theorem observed_coordinate_at_unit (f : PTm 2) (P a k N x A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (action : Γ ⊢[PRAAx] gcd P a ≐ one)
    (cap : Γ ⊢[PRAAx] summandsBounded f N x A one) :
    Γ ⊢[PRAAx] distanceBounded (observedCoordinateAtUnit f P a k N x t) (coordinate f P k N x)
      (N*A) (P*unit t) := by
  have factor := bounded_negative (radiusPoint one P) one P hP (radius_bounded one P hP)
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hP (unit_positive t) factor (numerator_distance_at_unit f P a k N x A t hP action cap))

theorem observed_coordinate (f : PTm 2) (P k N x A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] summandsBounded f N x A one) :
    Γ ⊢[PRAAx] distanceBounded (observedCoordinate f P k N x t) (coordinate f P k N x)
      (N*A) (P*unit t) :=
  observed_coordinate_at_unit f P one k N x A t hP (canonical_unit P hP) cap

#print axioms observed_coordinate_at_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumZetaCoordinate
