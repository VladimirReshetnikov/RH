import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNativeSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFrequencyDecay

/-! The horizontal quotient error at a signed Jacobi row is bounded by
the physical step times a geometric weight. A later common phase clock
pays the summed observation error. The fixed initial rows are included
in the same geometric bound. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalRate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiFrequencyDecay (frequency frequency_upper frequency_square momentCap)
open TerminalVacuumJacobiGaugeCoordinates (holomorphicIndex radialSquare)
open TerminalVacuumJacobiGaugeDecay (sample_decay)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample denominator denominator_positive)
open TerminalVacuumJacobiHorizontalIncrement (additionBudget horizontal_quotient)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNativeSlope (signedSlope slope_read sign_cases)
open TerminalVacuumJacobiQuotientBudget (rebase)
open TerminalVacuumJacobiSignedPhaseLinear (signed budget)
open TerminalVacuumJacobiSummand (halfIndex phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def sampleCap : PTm n := num 3*pw (num 3) (num 8)
def maxFrequency (B K : PTm n) := two*(K+num 3+B)
def initialMoment (B : PTm n) :=
  sampleCap*(maxFrequency B (num 8)*maxFrequency B (num 8))*unit (num 24)
def uniformMoment (B : PTm n) := initialMoment B+momentCap B
def errorCap (B : PTm n) := succ (num 16*uniformMoment B)
def observationBudget : PTm n := additionBudget+sampleCap*budget (zero : PTm n)
def clockCost (N K : PTm n) := observationBudget*(N*N)*unit (num 3*K)

theorem frequency_le (back : Bool) (N B j K : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] le (frequency back N j b) (maxFrequency B K) :=
  le_trans (frequency_upper back N B j b hN hB)
    (mul_le_mul_left two (add_le_add_right B (add_le_add_right (num 3) hj)))

private theorem compact_sample_bound (p q N c e H : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] bounded (holomorphicSample p q N c e H a b i) sampleCap one := by
  let O := phaseOrder N
  let r := remainder (holomorphicIndex N a b i) O
  let D := denominator N e
  have hO := order_positive N hN
  have hD := denominator_positive N e hN he
  have cap := bounded_product_one_right (le_refl one) (observation_bound q (c*radialSquare N H b i) D hD)
    (root_sample_bounded p O r hO (le_of_lt (remainder_range _ _ hO)))
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
    (by unfold sampleCap; ipra_le!) cap

theorem initial_moment_le (back : Bool) (N B j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] le j (num 8)) :
    let f := frequency back N j b
    Γ ⊢[PRAAx] le (sampleCap*(f*f)*unit (num 3*j)) (uniformMoment B*one) := by
  intro f
  let F := maxFrequency B (num 8)
  have z : Γ ⊢[PRAAx] le f F := frequency_le back N B j (num 8) b hN hB hj
  have j' : Γ ⊢[PRAAx] le (num 3*j) (num 24) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 3) hj)
  have cost : Γ ⊢[PRAAx] le (sampleCap*(f*f)*unit (num 3*j)) (initialMoment B) :=
    Common.mul_le_mul (mul_le_mul_left _ (Common.mul_le_mul z z)) (unit_monotone j')
  exact le_trans cost (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_add_right _ _))

theorem initial_moment (back : Bool) (N B j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j (num 8)) :
    let f := frequency back N j b
    Γ ⊢[PRAAx] le (sampleCap*(f*f)*unit (num 3*j)) (uniformMoment B*one) :=
  initial_moment_le back N B j b hN hB (le_of_lt hj)

theorem trailing_moment (back : Bool) (N B j : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] le (num 8) j) :
    let f := frequency back N j b
    Γ ⊢[PRAAx] le (sampleCap*(f*f)*unit (num 3*j)) (uniformMoment B*unit (num 6*j)) := by
  intro f
  let T := unit (num 3*j)
  let S := unit (num 6*j)
  have sq : Γ ⊢[PRAAx] le (f*f) (num 4*(succ B*succ B)*T) :=
    frequency_square back N B j b hN hB (le_trans (by ipra_le!) hj)
  have eq : Γ ⊢[PRAAx] S ≐ T*T :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 6*j ≐ num 3*j+num 3*j) (.eqRefl two)).eqTrans
      (pw_add two _ _)
  have budget : Γ ⊢[PRAAx] le (sampleCap*(f*f)*T) (momentCap B*(T*T)) := by
    unfold sampleCap momentCap
    ipra_le 3*𝔞(pw (num 3) (num 8))*𝔞 T*sl sq
  exact le_trans (le_congr (.eqRefl _) (congrMul (.eqRefl _) eq.eqSymm) budget)
    (mul_le_mul_right S (le_add_left _ _))

private theorem dependent_rate (negative back : Bool) (p q N c e H B K t h u j S : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hu : Γ ⊢[PRAAx] le one u)
    (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K) (hS : Γ ⊢[PRAAx] le one S)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (num 4*maxFrequency B K*u) N)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex (mode back N b j)) (signed negative (frequency back N j b)))
    (norm : Γ ⊢[PRAAx] bounded (holomorphicSample p q N c e H a b (mode back N b j)) sampleCap S)
    (moment : Γ ⊢[PRAAx] le (sampleCap*(frequency back N j b*frequency back N j b)*unit (num 3*j))
      (uniformMoment B*S)) :
    let i := mode back N b j
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) b i
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul X (signedSlope h (halfIndex i))) (errorCap B*u) (N*unit (num 3*j)) := by
  intro i X Y
  let f := frequency back N j b
  let T := unit (num 3*j)
  let U := unit t
  let M := uniformMoment B
  have cap := frequency_le back N B j K b hN hB (le_of_lt hj)
  have grow : Γ ⊢[PRAAx] le (num 4*f*u) (num 4*maxFrequency B K*u) :=
    mul_le_mul_right u (mul_le_mul_left (num 4) cap)
  have raw := horizontal_quotient negative p q N c e H t h f u sampleCap S zero a b i
    hN he hu hS hp hh (le_trans grow small) hf norm
  have hT := unit_positive (Γ := Γ) (num 3*j)
  have rebased := rebase _ _ h N f u t sampleCap S M T zero hN hu hS hT moment raw
  have size : Γ ⊢[PRAAx] le T (unit (num 3*K)) := unit_monotone (mul_le_mul_left (num 3) (le_of_lt hj))
  have obs : Γ ⊢[PRAAx] le (observationBudget*(N*N)*T) ((u*u)*U) :=
    le_trans (le_trans (mul_le_mul_left (observationBudget*(N*N)) size) paid)
      (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U (Common.one_le_mul _ _ hu hu)))
  have first : Γ ⊢[PRAAx] le one (N*T) := Common.one_le_mul _ _ hN hT
  have second := Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hu) hT) (unit_positive t)
  have fits : Γ ⊢[PRAAx] le
      ((num 16*M*(u*u)*U+observationBudget*(N*N)*T)*(N*T))
      ((errorCap B*u)*((N*u*T)*U)) := by
    change Γ ⊢[PRAAx] le ((num 16*M*(u*u)*U+observationBudget*(N*N)*T)*(N*T))
      ((succ (num 16*M)*u)*((N*u*T)*U))
    ipra_le 𝔞 N*𝔞 T*sl obs
  exact distance_radius_mono _ _ _ _ _ _ second first fits
    (distance_congr (.eqRefl _) (qmul_congr (.eqRefl X) (slope_read negative h f (halfIndex i) hf).eqSymm)
      (.eqRefl _) (.eqRefl _) rebased)

private theorem at_sign (negative back : Bool) (p q N c e H B K t h u j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (hu : Γ ⊢[PRAAx] le one u) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (late : Γ ⊢[PRAAx] le (num 6*K) q) (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (num 4*maxFrequency B K*u) N)
    (hf : Γ ⊢[PRAAx] ZT.eq (halfIndex (mode back N b j)) (signed negative (frequency back N j b))) :
    let i := mode back N b j
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) b i
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul X (signedSlope h (halfIndex i))) (errorCap B*u) (N*unit (num 3*j)):= by
  intro i X Y
  have qLate := le_trans (mul_le_mul_left (num 6) (le_of_lt hj)) late
  refine .orE (lt_or_le j (num 8)) ?_ ?_
  · exact dependent_rate negative back p q N c e H B K t h u j one a b hN.wk he.wk hu.wk hB.wk hj.wk
      (le_refl one) hp.wk hh.wk paid.wk small.wk hf.wk
      (compact_sample_bound p q N c e H a b i hN.wk he.wk) (initial_moment back N B j b hN.wk hB.wk Prf.hyp0)
  · exact dependent_rate negative back p q N c e H B K t h u j (unit (num 6*j)) a b hN.wk he.wk hu.wk hB.wk hj.wk
      (unit_positive _) hp.wk hh.wk paid.wk small.wk hf.wk
      (sample_decay back p q N c e H j a b hN.wk he.wk hc.wk Prf.hyp0 qLate.wk)
      (trailing_moment back N B j b hN.wk hB.wk Prf.hyp0)

/-- The sign-free original Jacobi row has a horizontal quotient error
proportional to the physical step and to 2^(-3j). -/
theorem row_rate (back : Bool) (p q N c e H B K t h u j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (hu : Γ ⊢[PRAAx] le one u) (hB : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (late : Γ ⊢[PRAAx] le (num 6*K) q) (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (num 4*maxFrequency B K*u) N) :
    let i := mode back N b j
    let X := holomorphicSample p q N c e H a b i
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) b i
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul X (signedSlope h (halfIndex i))) (errorCap B*u) (N*unit (num 3*j)) := by
  intro i X Y
  exact .orE (sign_cases (halfIndex i))
    (at_sign false back p q N c e H B K t h u j a b hN.wk he.wk hc.wk hu.wk hB.wk hj.wk hp.wk hh.wk
      late.wk paid.wk small.wk Prf.hyp0)
    (at_sign true back p q N c e H B K t h u j a b hN.wk he.wk hc.wk hu.wk hB.wk hj.wk hp.wk hh.wk
      late.wk paid.wk small.wk Prf.hyp0)

#print axioms row_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHorizontalRate
