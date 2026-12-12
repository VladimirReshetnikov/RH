import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedCentreDecay

/-! Summable Taylor remainder for signed coordinate steps at the
original finite Jacobi mode addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedRate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiSignedIncrement (signed_increment)
open TerminalVacuumJacobiSignedCentreDecay (later_fixed)
open TerminalVacuumJacobiSignedInterval (centreCases)
open TerminalVacuumJacobiFrequencyDecay (frequency)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare)
open TerminalVacuumJacobiGaugeDecay (radial_decay)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample denominator_positive)
open TerminalVacuumJacobiHorizontalRate
  (maxFrequency frequency_le initial_moment_le trailing_moment uniformMoment sampleCap)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiNativeSlope (signedSlope)
open TerminalVacuumJacobiSummand (halfIndex)
open TerminalVacuumJacobiSignedGeometry (size displacement)
open TerminalVacuumJacobiVerticalIncrement (extent observationBudget)
open TerminalVacuumJacobiVerticalRate (errorCap clockCost)
open TerminalVacuumJacobiVerticalPhase (phaseCap budgetAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The local mode estimate works with a fixed address even when the
later coordinate lies in the next quotient interval. The factor expands
the Gaussian cap without changing the required observation clock. -/
private theorem fixed_rate (back : Bool)
    (p q N d h H t B K j F S : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*(size u v)) N)
    (moment : Γ ⊢[PRAAx] le (sampleCap*(frequency back N j b*frequency back N j b)*unit (num 3*j))
      (uniformMoment B*S))
    (weights : let c := numerator d h
               let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator h)
               let i := mode back N b j
               Γ ⊢[PRAAx] bounded (observation (c*radialSquare N H b i) D q) (num 3*F) S ⋏
                   bounded (observation (c*radialSquare N H (b+v) i) D q) (num 3*F) S) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H (a+u) (b+v) (mode back N b j)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      ((F*errorCap d B)*((size u v)*(size u v))) ((N*N)*unit (num 3*j)) := by
  intro c e X Y
  let i := mode back N b j
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let f := frequency back N j b
  let T := unit (num 3*j)
  let U := unit t
  let A := extent d
  let C : PTm n := phaseCap
  let R₀ : PTm n := num 3
  let R := R₀*F
  let m := size u v
  let G := A*f*m
  let M := uniformMoment B
  let J := observationBudget R₀ one
  have f_le := frequency_le back N B j K b hN band (le_of_lt hj)
  have localStep : Γ ⊢[PRAAx] le G N :=
    le_trans (mul_le_mul_right m (mul_le_mul_left A f_le)) small
  have raw := signed_increment p q N d h H t R S a b u v i hN hd hS localStep
    early late hp hh clock weights
  have hT : Γ ⊢[PRAAx] le one T := unit_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have larger := unit_monotone (mul_le_mul_left (num 3) (le_of_lt hj))
  have obs : Γ ⊢[PRAAx] le (J*(N*N)*T) ((m*m)*U) :=
    le_trans (le_trans (mul_le_mul_left (J*(N*N)) larger) paid)
      (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U (Common.one_le_mul _ _ step step)))
  have budget : Γ ⊢[PRAAx] le (observationBudget R S) ((F*J)*S) := by
    unfold J R R₀ observationBudget
    ipra_le (12*𝔞 F*𝔞 C+6*𝔞 F*𝔞(budgetAt zero))*sl hS+20*𝔞 C*𝔞 S*sl hF
  have hNN := Common.one_le_mul _ _ hN hN
  have h₀ := Common.one_le_mul _ _ hS (Common.one_le_mul _ _ hNN hU)
  have h₁ := Common.one_le_mul _ _ hNN hT
  have error : Γ ⊢[PRAAx] le
      ((num 6*R*C*(G*G)*U+observationBudget R S*(N*N))*((N*N)*T))
      (((F*errorCap d B)*(m*m))*(S*((N*N)*U))) := by
    change Γ ⊢[PRAAx] le ((num 6*R*C*(G*G)*U+observationBudget R S*(N*N))*((N*N)*T))
      (((F*succ (num 6*(A*A)*M))*(m*m))*(S*((N*N)*U)))
    change Γ ⊢[PRAAx] le ((R₀*C)*(f*f)*T) (M*S) at moment
    unfold G R
    ipra_le 6*𝔞 F*(𝔞 A)^2*(𝔞 m)^2*(𝔞 N)^2*𝔞 U*sl moment+
      𝔞 F*𝔞 S*(𝔞 N)^2*sl obs+(𝔞 N)^4*𝔞 T*sl budget
  exact distance_radius_mono _ _ _ _ _ _ h₀ h₁ error
    raw

/-- The signed Taylor error decays geometrically on each actual
address, with the same moment bound for all three centers. -/
theorem row_rate (back : Bool) (p q N d h H t B K j : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*(size u v)) N)
    (centre : Γ ⊢[PRAAx] centreCases N b (b+v)) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H (a+u) (b+v) (mode back N b j)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      ((num 64*errorCap d B)*((size u v)*(size u v))) ((N*N)*unit (num 3*j)) := by
  intro c e X Y
  let i := mode back N b j
  let b' := b+v
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  have r := coefficient_range d h hd
  have hD := denominator_positive N e hN r.andE₁
  have scale : Γ ⊢[PRAAx] le e c := le_trans (by ipra_le!) r.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  have wide : Γ ⊢[PRAAx] le (num 3) (num 3*num 64) := by ipra_le!
  refine .orE (lt_or_le (num 8) j) ?_ ?_
  · have large : lt (num 8) j :: Γ ⊢[PRAAx] le (num 9) j := Prf.hyp0
    have hS : lt (num 8) j :: Γ ⊢[PRAAx] le one (unit (num 6*j)) := unit_positive _
    have atJ : lt (num 8) j :: Γ ⊢[PRAAx] le (num 6*j) q :=
      le_trans (mul_le_mul_left (num 6) (le_of_lt hj.wk)) qTail.wk
    have earlyNorm := bounded_radius_mono_same hS wide.wk
      (radial_decay back q N c e H j b hN.wk r.andE₁.wk scale.wk (le_of_lt large) atJ)
    have lateNorm := later_fixed back q N c e H j K b b' hN.wk r.andE₁.wk scale.wk large hj.wk qTail.wk centre.wk
    exact fixed_rate back p q N d h H t B K j (num 64) (unit (num 6*j)) a b u v hN.wk hd.wk step.wk
      hF.wk hS early.wk late.wk band.wk hj.wk hp.wk hh.wk clock.wk paid.wk small.wk
      (trailing_moment back N B j b hN.wk band.wk (le_of_lt large)) (.andI earlyNorm lateNorm)
  · have norm (y : ZT n) : le j (num 8) :: Γ ⊢[PRAAx]
        bounded (observation (c*radialSquare N H y i) D q) (num 3*num 64) one :=
      bounded_radius_mono_same (le_refl one) (by ipra_le!) (observation_bound q _ D hD.wk)
    exact fixed_rate back p q N d h H t B K j (num 64) one a b u v hN.wk hd.wk step.wk
      hF.wk (le_refl one) early.wk late.wk band.wk hj.wk hp.wk hh.wk clock.wk paid.wk small.wk
      (initial_moment_le back N B j b hN.wk band.wk Prf.hyp0) (.andI (norm b) (norm b'))

#print axioms row_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedRate
