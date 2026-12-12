import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentredModes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHorizontalRate

/-! On one quotient interval, the actual signed Jacobi vertical row
has a geometric first-order remainder with a computed observation
clock. Its coefficient is the horizontal derivative times beta. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalRate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiCentredModes (same_mode radial_congr sample_congr)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiComplexSlope (betaSample vertical_eq)
open TerminalVacuumJacobiFrequencyDecay (frequency)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare)
open TerminalVacuumJacobiGaugeDecay (radial_decay)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample denominator_positive)
open TerminalVacuumJacobiHorizontalRate
  (maxFrequency frequency_le initial_moment trailing_moment uniformMoment sampleCap)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNativeSlope (signedSlope slope_read sign_cases)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex)
open TerminalVacuumJacobiVerticalIncrement (extent observationBudget vertical_quotient)
open TerminalVacuumJacobiVerticalPhase (phaseCap budgetAt)
open TerminalVacuumJacobiVerticalRadial (lowerTime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def errorCap (d B : PTm n) := succ (num 6*(extent d*extent d)*uniformMoment B)

def clockCost (N K : PTm n) := observationBudget (num 3) one*(N*N)*unit (num 3*K)

private theorem signed_rate (negative back : Bool)
    (p q N d h H t u B K j S : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hu : Γ ⊢[PRAAx] le one u) (hS : Γ ⊢[PRAAx] le one S)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*u) N)
    (centre : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat u) N))
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex (mode back N b j)) (signed negative (frequency back N j b)))
    (moment : Γ ⊢[PRAAx] le (sampleCap*(frequency back N j b*frequency back N j b)*unit (num 3*j))
      (uniformMoment B*S))
    (weights : let c := numerator d h
               let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator h)
               let i := mode back N b j
               Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b i) D q) (num 3) S ⋏
                   bounded (observation (c*radialSquare N H (b+ZT.ofNat u) i) D q) (num 3) S) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H a (b+ZT.ofNat u) (mode back N (b+ZT.ofNat u) j)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul (betaSample d h) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      (errorCap d B*u) (N*unit (num 3*j)) := by
  intro c e X Y
  let i := mode back N b j
  let b' := b+ZT.ofNat u
  let i' := mode back N b' j
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let f := frequency back N j b
  let T := unit (num 3*j)
  let U := unit t
  let A := extent d
  let C : PTm n := phaseCap
  let R : PTm n := num 3
  let G := A*f*u
  let M := uniformMoment B
  let J := observationBudget R one
  have f_le := frequency_le back N B j K b hN band (le_of_lt hj)
  have localStep : Γ ⊢[PRAAx] le G N :=
    le_trans (mul_le_mul_right u (mul_le_mul_left A f_le)) small
  have laterWeight : Γ ⊢[PRAAx] bounded (observation (lowerTime negative N c H u b i) D q) R S := by
    cases negative
    · exact weights.andE₁
    · exact weights.andE₂
  have raw := vertical_quotient negative p q N d h H t f u R S a b i hN hd hu hS localStep
    early late hp hh clock index (.andI weights.andE₁ laterWeight)
  have chart := sample_congr p q N c e H a b' i i' hN (same_mode back N j b b' centre)
  have exactLate : Γ ⊢[PRAAx] qmul (radiusPoint N u)
      (qsub (holomorphicSample p q N c e H a b' i) X) ≐ qmul (radiusPoint N u) (qsub Y X) :=
    qmul_congr (.eqRefl _) (qsub_congr chart (.eqRefl X))
  have native : Γ ⊢[PRAAx] signedSlope h (signed negative f) ≐ signedSlope h (halfIndex i) := by
    have reflexive : Γ ⊢[PRAAx] ZT.eq (signed negative f) (signed negative f) := ZT.derive rfl
    exact (slope_read negative h f _ reflexive).eqTrans (slope_read negative h f _ index).eqSymm
  have slope := (vertical_eq d h (signed negative f)).eqTrans (qmul_congr native (.eqRefl _))
  have derivative : Γ ⊢[PRAAx] qmul X (TerminalVacuumJacobiComplexSlope.verticalSlope d h (signed negative f)) ≐
      qmul (betaSample d h) (qmul X (signedSlope h (halfIndex i))) := by
    let Z := betaSample d h
    let L := signedSlope h (halfIndex i)
    exact (qmul_congr (.eqRefl X) slope).eqTrans
      ((qmul_associative X L Z).eqSymm.eqTrans (qmul_commutative (qmul X L) Z))
  have hT : Γ ⊢[PRAAx] le one T := unit_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have larger := unit_monotone (mul_le_mul_left (num 3) (le_of_lt hj))
  have obs : Γ ⊢[PRAAx] le (J*(N*N)*T) ((u*u)*U) :=
    le_trans (le_trans (mul_le_mul_left (J*(N*N)) larger) paid)
      (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U (Common.one_le_mul _ _ hu hu)))
  have budget : Γ ⊢[PRAAx] le (observationBudget R S) (J*S) := by
    unfold J observationBudget
    ipra_le (4*𝔞 R*𝔞 C+2*𝔞 R*𝔞(budgetAt zero))*sl hS
  have h₀ := Common.one_le_mul _ _ hu (Common.one_le_mul _ _ hS (Common.one_le_mul _ _
    (Common.one_le_mul _ _ hN hN) hU))
  have h₁ := Common.one_le_mul _ _ hN hT
  have error : Γ ⊢[PRAAx] le
      ((N*(num 6*R*C*(G*G)*U+observationBudget R S*(N*N)))*(N*T))
      ((errorCap d B*u)*(u*(S*((N*N)*U)))) := by
    change Γ ⊢[PRAAx] le ((N*(num 6*R*C*(G*G)*U+observationBudget R S*(N*N)))*(N*T))
      ((succ (num 6*(A*A)*M)*u)*(u*(S*((N*N)*U))))
    change Γ ⊢[PRAAx] le ((R*C)*(f*f)*T) (M*S) at moment
    unfold G
    ipra_le 6*(𝔞 A)^2*(𝔞 u)^2*(𝔞 N)^2*𝔞 U*sl moment+
      𝔞 S*(𝔞 N)^2*sl obs+(𝔞 N)^4*𝔞 T*sl budget
  exact distance_radius_mono _ _ _ _ _ _ h₀ h₁ error
    (distance_congr exactLate derivative (.eqRefl _) (.eqRefl _) raw)

private theorem selected_sign (negative back : Bool) (p q N d h H t u B K j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hu : Γ ⊢[PRAAx] le one u)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*u) N)
    (centre : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat u) N))
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex (mode back N b j)) (signed negative (frequency back N j b))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H a (b+ZT.ofNat u) (mode back N (b+ZT.ofNat u) j)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul (betaSample d h) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      (errorCap d B*u) (N*unit (num 3*j)) := by
  intro c e X Y
  let b' := b+ZT.ofNat u
  let i := mode back N b j
  let i' := mode back N b' j
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  have r := coefficient_range d h hd
  have hD := denominator_positive N e hN r.andE₁
  have scale : Γ ⊢[PRAAx] le e c := le_trans (by ipra_le!) r.andE₂.andE₁
  have smallJ := le_trans (mul_le_mul_left (num 6) (le_of_lt hj)) qTail
  have same := radial_congr q N c H D b' i i' (same_mode back N j b b' centre)
  refine .orE (lt_or_le j (num 8)) ?_ ?_
  · have norm (y : ZT n) : lt j (num 8) :: Γ ⊢[PRAAx]
        bounded (observation (c*radialSquare N H y i) D q) (num 3) one :=
      bounded_radius_mono_same (le_refl one) (by ipra_le!) (observation_bound q _ D hD.wk)
    exact signed_rate negative back p q N d h H t u B K j one a b hN.wk hd.wk hu.wk
      (le_refl one) early.wk late.wk band.wk hj.wk hp.wk hh.wk clock.wk paid.wk small.wk centre.wk index.wk
      (initial_moment back N B j b hN.wk band.wk Prf.hyp0) (.andI (norm b) (norm b'))
  · have left := radial_decay back q N c e H j b hN.wk r.andE₁.wk scale.wk Prf.hyp0 smallJ.wk
    have right := radial_decay back q N c e H j b' hN.wk r.andE₁.wk scale.wk Prf.hyp0 smallJ.wk
    exact signed_rate negative back p q N d h H t u B K j (unit (num 6*j)) a b hN.wk hd.wk hu.wk
      (unit_positive _) early.wk late.wk band.wk hj.wk hp.wk hh.wk clock.wk paid.wk small.wk centre.wk index.wk
      (trailing_moment back N B j b hN.wk band.wk Prf.hyp0)
      (.andI left (bound_congr same.eqSymm.wk (.eqRefl _) (.eqRefl _) right))

/-- The native vertical quotient at either signed row has summable
error proportional to the physical step. -/
theorem row_rate (back : Bool) (p q N d h H t u B K j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hu : Γ ⊢[PRAAx] le one u)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat u)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*u) N)
    (centre : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat u) N)) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H a (b+ZT.ofNat u) (mode back N (b+ZT.ofNat u) j)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint N u) (qsub Y X))
      (qmul (betaSample d h) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      (errorCap d B*u) (N*unit (num 3*j)) := by
  intro c e X Y
  exact .orE (sign_cases (halfIndex (mode back N b j)))
    (selected_sign false back p q N d h H t u B K j a b hN.wk hd.wk hu.wk early.wk late.wk
      band.wk hj.wk hp.wk hh.wk clock.wk qTail.wk paid.wk small.wk centre.wk Prf.hyp0)
    (selected_sign true back p q N d h H t u B K j a b hN.wk hd.wk hu.wk early.wk late.wk
      band.wk hj.wk hp.wk hh.wk clock.wk qTail.wk paid.wk small.wk centre.wk Prf.hyp0)

#print axioms row_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalRate
