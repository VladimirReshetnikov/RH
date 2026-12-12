import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiAcrossWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedTail
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The original windows satisfy the signed complex Taylor estimate
across either adjacent center. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedOriginalWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumJacobiAddressedWindow (window)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiSignedGeometry (size displacement)
open TerminalVacuumJacobiSignedInterval (centre_cases)
open TerminalVacuumJacobiSignedTail (tail_for_centres)
open TerminalVacuumJacobiSignedWindow (fixed_window_rate)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subtract_same (X Y W : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub Y X) (qsub W X) ≐ qsub Y W := by
  ipra_gauss_eq

theorem window_rate (p q N d h H B M t : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) (short : Γ ⊢[PRAAx] lt (zabs v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N (succ M)) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*size u v) N)
    (high : Γ ⊢[PRAAx] le (num 8) M)
    (cut : Γ ⊢[PRAAx] le (N*N) (((size u v)*(size u v))*unit (num 6*M))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicWindow p q N c e H (succ M) a b
    let Y := holomorphicWindow p q N c e H (succ M) (a+u) (b+v)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (derivativeWindow p q N c e H h (succ M) a b))
      (errorCap d B*((size u v)*(size u v))) (num 7*(N*N)) := by
  intro c e X Y
  let K := succ M
  let a' := a+u
  let b' := b+v
  let W := window p q N c e H K a' b' b
  let Z := qmul (displacement d h N u v) (derivativeWindow p q N c e H h K a b)
  let m := size u v
  let C : PTm n := TerminalVacuumJacobiCentreShiftBound.cap
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (Common.one_le_mul _ _ hN hN)
  have coeff := coefficient_range d h hd
  have hc : Γ ⊢[PRAAx] le e c := le_trans (by ipra_le!) coeff.andE₂.andE₁
  have centre := centre_cases N b v hN short
  have fixed := fixed_window_rate p q N d h H B K t a b u v hN hd step early late
    band hp hh clock qTail paid small centre
  have originalTail := tail_for_centres p q N c e H M a' b' b hN coeff.andE₁ hc high qTail centre
  have tail := distance_radius_mono Y W C (unit (num 6*M)) ((num 7*C)*(m*m)) (num 7*(N*N))
    (unit_positive _) hD
    (le_congr (by ipra_ring) (by unfold m; ipra_ring) (mul_le_mul_left (num 7*C) cut)) originalTail
  have shifted := bound_congr (subtract_same X Y W).eqSymm (.eqRefl _) (.eqRefl _) tail
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold C m errorCap; ipra_ring) (.eqRefl _)
    (distance_triangle_same (qsub Y X) (qsub W X) Z _ _ _ hD shifted fixed)

#print axioms window_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedOriginalWindow
