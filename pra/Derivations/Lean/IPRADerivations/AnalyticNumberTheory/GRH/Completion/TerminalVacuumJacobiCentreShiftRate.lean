import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiComplexRate

/-! At a one-cut displacement, fixed addresses stay within one mode
of the recentered ones. A fixed factor pays that change of decay. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShiftRate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_same bounded_radius_mono_den)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumJacobiCentreShift (positive_at negative_at)
open TerminalVacuumJacobiCentredModes (radial_congr)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiComplexRate (fixed_rate)
open TerminalVacuumJacobiFrequencyDecay (frequency)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare)
open TerminalVacuumJacobiGaugeDecay (radial_decay)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample denominator_positive)
open TerminalVacuumJacobiHorizontalRate (maxFrequency initial_moment_le trailing_moment)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiNativeSlope (signedSlope sign_cases)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (halfIndex)
open TerminalVacuumJacobiVerticalArguments (displacement)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (errorCap clockCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_pred (N j : PTm n) (O O' : ZT n)
    (hj : Γ ⊢[PRAAx] le one j)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient O' N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] ZT.eq (mode true N O j) (mode true N O' (pred j)) := by
  have read := ZT.toZ_eq (negative_at N (pred j) O O' next)
  have eq := natEq (Common.pos_of_one_le' j hj)
  apply ZT.derive
  simp only [mode,stepIndex,if_true,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at read ⊢
  ipra_simps
  linear_combination read-eq

/-- The later Gaussian at the fixed earlier address keeps its
geometric decay, with the factor corresponding to one lost mode. -/
theorem later_decay (back : Bool) (q N c e H j K : PTm n) (b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 9) j) (hj : Γ ⊢[PRAAx] lt j K)
    (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient b' N) (quotient b N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] bounded
      (observation (c*radialSquare N H b' (mode back N b j))
        (TerminalVacuumJacobiGaugeSamples.denominator N e) q) (num 3*num 64) (unit (num 6*j)) := by
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let S := unit (num 6*j)
  have low : Γ ⊢[PRAAx] le (num 8) j := le_trans (by ipra_le!) high
  have hS : Γ ⊢[PRAAx] le one S := unit_positive _
  cases back
  · have shifted := radial_decay false q N c e H (succ j) b' hN he hc
      (le_trans low (le_succ_self j)) (le_trans (mul_le_mul_left (num 6) hj) qTail)
    have size := unit_monotone (Γ := Γ) (mul_le_mul_left (num 6) (le_succ_self j))
    exact bound_congr (radial_congr q N c H D b' _ _ (positive_at N j b b' next)).eqSymm
      (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_same hS (by ipra_le!) (bounded_radius_mono_den hS size shifted))
  · let k := pred j
    have hj₁ : Γ ⊢[PRAAx] le one j := le_trans (by ipra_le!) high
    have eq : Γ ⊢[PRAAx] succ k ≐ j := (Common.pos_of_one_le' j hj₁).eqSymm
    have kHigh : Γ ⊢[PRAAx] le (num 8) k := by
      have l : Γ ⊢[PRAAx] le (num 9) (succ k) := le_congr (.eqRefl _) eq.eqSymm high
      ipra_le sl l
    have leK : Γ ⊢[PRAAx] le k K :=
      le_trans (le_congr (.eqRefl _) eq (le_succ_self k)) (le_of_lt hj)
    have shifted := radial_decay true q N c e H k b' hN he hc kHigh
      (le_trans (mul_le_mul_left (num 6) leK) qTail)
    have time : Γ ⊢[PRAAx] num 6*j ≐ num 6*k+num 6 :=
      (congrMul (.eqRefl _) eq.eqSymm).eqTrans (by ipra_ring)
    have units : Γ ⊢[PRAAx] S ≐ unit (num 6*k)*num 64 :=
      (congrAp2 powF time (.eqRefl two)).eqTrans
        ((pw_add two _ _).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 6)))
    have scaled : Γ ⊢[PRAAx] le (num 3*S) ((num 3*num 64)*unit (num 6*k)) :=
      le_congr (congrMul (.eqRefl _) units).eqSymm (by ipra_ring) (le_refl _)
    exact bound_congr (radial_congr q N c H D b' _ _ (negative_pred N j b b' hj₁ next)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ (unit_positive _) hS scaled shifted)

private theorem signed_rate (negative back : Bool) (p q N d h H t u v B K j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v))
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*(u+v)) N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient (b+ZT.ofNat v) N) (quotient b N+ZT.ofNat one))
    (index : Γ ⊢[PRAAx] ZT.eq (halfIndex (mode back N b j)) (signed negative (frequency back N j b))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) (b+ZT.ofNat v) (mode back N b j)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      ((num 64*errorCap d B)*((u+v)*(u+v))) ((N*N)*unit (num 3*j)) := by
  intro c e X Y
  let i := mode back N b j
  let b' := b+ZT.ofNat v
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
    have lateNorm := later_decay back q N c e H j K b b' hN.wk r.andE₁.wk scale.wk large hj.wk qTail.wk next.wk
    exact fixed_rate negative back p q N d h H t u v B K j (num 64) (unit (num 6*j)) a b hN.wk hd.wk step.wk
      hF.wk hS early.wk late.wk band.wk hj.wk hp.wk hh.wk clock.wk paid.wk small.wk index.wk
      (trailing_moment back N B j b hN.wk band.wk (le_of_lt large)) (.andI earlyNorm lateNorm)
  · have norm (y : ZT n) : le j (num 8) :: Γ ⊢[PRAAx]
        bounded (observation (c*radialSquare N H y i) D q) (num 3*num 64) one :=
      bounded_radius_mono_same (le_refl one) (by ipra_le!) (observation_bound q _ D hD.wk)
    exact fixed_rate negative back p q N d h H t u v B K j (num 64) one a b hN.wk hd.wk step.wk
      hF.wk (le_refl one) early.wk late.wk band.wk hj.wk hp.wk hh.wk clock.wk paid.wk small.wk index.wk
      (initial_moment_le back N B j b hN.wk band.wk Prf.hyp0) (.andI (norm b) (norm b'))

theorem row_rate (back : Bool) (p q N d h H t u v B K j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v))
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hj : Γ ⊢[PRAAx] lt j K)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*(u+v)) N)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient (b+ZT.ofNat v) N) (quotient b N+ZT.ofNat one)) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicSample p q N c e H a b (mode back N b j)
    let Y := holomorphicSample p q N c e H (a+ZT.ofNat u) (b+ZT.ofNat v) (mode back N b j)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (qmul X (signedSlope h (halfIndex (mode back N b j)))))
      ((num 64*errorCap d B)*((u+v)*(u+v))) ((N*N)*unit (num 3*j)) := by
  intro c e X Y
  exact .orE (sign_cases (halfIndex (mode back N b j)))
    (signed_rate false back p q N d h H t u v B K j a b hN.wk hd.wk step.wk early.wk late.wk band.wk
      hj.wk hp.wk hh.wk clock.wk qTail.wk paid.wk small.wk next.wk Prf.hyp0)
    (signed_rate true back p q N d h H t u v B K j a b hN.wk hd.wk step.wk early.wk late.wk band.wk
      hj.wk hp.wk hh.wk clock.wk qTail.wk paid.wk small.wk next.wk Prf.hyp0)

#print axioms later_decay
#print axioms row_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShiftRate
