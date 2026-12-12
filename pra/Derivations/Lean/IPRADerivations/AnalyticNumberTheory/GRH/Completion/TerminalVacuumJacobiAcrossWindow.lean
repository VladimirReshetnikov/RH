import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShiftWindow
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! A short simultaneous displacement has a uniform quadratic
remainder whether it stays in the interval or crosses its next cut. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiAcrossWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_same distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumJacobiAddressedWindow (window)
open TerminalVacuumJacobiCentreShiftBound (tail_bound)
open TerminalVacuumJacobiCentreShiftWindow (fixed_window_rate)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiQuotientInterval (stay_or_advance)
open TerminalVacuumJacobiVerticalArguments (displacement)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)
open TerminalVacuumJacobiVerticalWindow (pairError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorCap (d B : PTm n) :=
  num 8*(num 64*pairError d B)+num 7*TerminalVacuumJacobiCentreShiftBound.cap

private theorem subtract_same (X Y W : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub Y X) (qsub W X) ≐ qsub Y W := by
  ipra_gauss_eq

/-- The finite Taylor remainder is uniform through a single cut.
The cutoff reserve pays both exchanged modes before cancellation of
the complex step. -/
theorem window_rate_at_reserve (p q N d h H B M t u v : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v)) (short : Γ ⊢[PRAAx] lt v N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N (succ M)) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*(u+v)) N)
    (high : Γ ⊢[PRAAx] le (num 8) M) (cut : Γ ⊢[PRAAx] le (N*N) (((u+v)*(u+v))*unit (num 6*M))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicWindow p q N c e H (succ M) a b
    let Y := holomorphicWindow p q N c e H (succ M) (a+ZT.ofNat u) (b+ZT.ofNat v)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (derivativeWindow p q N c e H h (succ M) a b))
      (errorCap d B*((u+v)*(u+v))) (num 7*(N*N)) := by
  intro c e X Y
  let K := succ M
  let a' := a+ZT.ofNat u
  let b' := b+ZT.ofNat v
  let W := window p q N c e H K a' b' b
  let Z := qmul (displacement d h N u v) (derivativeWindow p q N c e H h K a b)
  let m := u+v
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (Common.one_le_mul _ _ hN hN)
  have widened : Γ ⊢[PRAAx] le (num 8*pairError d B) (errorCap d B) := by
    unfold errorCap
    ipra_le!
  have coeff := coefficient_range d h hd
  have hc : Γ ⊢[PRAAx] le e c := le_trans (by ipra_le!) coeff.andE₂.andE₁
  refine .orE (stay_or_advance N v b hN short) ?_ ?_
  · have base := TerminalVacuumJacobiComplexWindow.window_rate p q N d h H B K t u v a b
      hN.wk hd.wk step.wk early.wk late.wk band.wk hp.wk hh.wk clock.wk qTail.wk paid.wk small.wk Prf.hyp0
    exact distance_radius_mono_same hD.wk (mul_le_mul_right (m*m) widened.wk)
      (distance_congr (.eqRefl _) (.eqRefl _) (by unfold m; ipra_ring) (.eqRefl _) base)
  · have fixed := fixed_window_rate p q N d h H B K t u v a b hN.wk hd.wk step.wk early.wk late.wk
      band.wk hp.wk hh.wk clock.wk qTail.wk paid.wk small.wk Prf.hyp0
    let C : PTm n := TerminalVacuumJacobiCentreShiftBound.cap
    have originalTail := tail_bound p q N c e H M a' b' b hN.wk coeff.andE₁.wk hc.wk
      high.wk qTail.wk Prf.hyp0
    have tail := distance_radius_mono Y W C (unit (num 6*M)) ((num 7*C)*(m*m)) (num 7*(N*N))
      (unit_positive _) hD.wk
      (le_congr (by ipra_ring) (by unfold m; ipra_ring) (mul_le_mul_left (num 7*C) cut.wk)) originalTail
    have shifted := bound_congr (subtract_same X Y W).eqSymm (.eqRefl _) (.eqRefl _) tail
    exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold C m errorCap; ipra_ring) (.eqRefl _)
      (distance_triangle_same (qsub Y X) (qsub W X) Z _ _ _ hD.wk shifted fixed)

theorem window_rate (p q N d h H B M t u v : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (u+v)) (short : Γ ⊢[PRAAx] lt v N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+ZT.ofNat v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N (succ M)) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*(u+v)) N)
    (high : Γ ⊢[PRAAx] le (num 8) M) (cut : Γ ⊢[PRAAx] le (N*N) (unit (num 6*M))) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicWindow p q N c e H (succ M) a b
    let Y := holomorphicWindow p q N c e H (succ M) (a+ZT.ofNat u) (b+ZT.ofNat v)
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (derivativeWindow p q N c e H h (succ M) a b))
      (errorCap d B*((u+v)*(u+v))) (num 7*(N*N)) := by
  have square := Common.one_le_mul _ _ step step
  have scaled : Γ ⊢[PRAAx] le (unit (num 6*M)) (((u+v)*(u+v))*unit (num 6*M)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ square)
  exact window_rate_at_reserve p q N d h H B M t u v a b hN hd step short early late band hp hh clock qTail paid
    small high (le_trans cut scaled)

#print axioms window_rate_at_reserve
#print axioms window_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiAcrossWindow
