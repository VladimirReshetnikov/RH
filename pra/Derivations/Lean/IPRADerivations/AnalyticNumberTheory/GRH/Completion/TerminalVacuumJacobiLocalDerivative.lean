import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiExternalStepQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLocalStepBudget

/-! The literal native Jacobi values and derivative satisfy the local
signed difference quotient estimate on a computed physical neighborhood. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLocalDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open TerminalVacuumJacobiExternalStepQuotient (clock)
open TerminalVacuumJacobiGaugeNameQuotient (valueAccuracy)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiLateQuotientSchedule (later)
open TerminalVacuumJacobiLocalStepBudget (accuracy neighborhood)
open TerminalVacuumJacobiSignedGeometry (displacement size)
open TerminalVacuumJacobiSmallStep (reserve)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quotient (N d H B t i j l r : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (neighborhood d B t)*size u v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hI : Γ ⊢[PRAAx] le (valueAccuracy (reserve N (size u v)) (accuracy t)) (unit i))
    (hJ : Γ ⊢[PRAAx] le (valueAccuracy (reserve N (size u v)) (accuracy t)) (unit j))
    (hL : Γ ⊢[PRAAx] le (accuracy t) (unit l))
    (hR : Γ ⊢[PRAAx] le (clock d (reserve N (size u v)) (accuracy t)) r) :
    let X := ap2 TerminalVacuumJacobiGaugeValueName.nameF i (TerminalVacuumJacobiGaugeValueName.data N d H a b)
    let Y := ap2 TerminalVacuumJacobiGaugeValueName.nameF j (TerminalVacuumJacobiGaugeValueName.data N d H (a+u) (b+v))
    let D := ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b)
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d r N u v)) (qsub Y X)) D one (unit t) := by
  intro X Y D
  let A := reserve N (size u v)
  let E := accuracy t
  let T := clock d A E
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ (by ipra_le!) (unit_positive t)
  have paid := TerminalVacuumJacobiLocalStepBudget.paid N d H B t u v step small
  ipra_obtain ⟨hA,relative,short,cut,budget⟩ := paid
  have cut' : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ (later N d H B A E T).lastMode)*size u v) N := cut
  have clocks := TerminalVacuumJacobiLateQuotientSchedule.paid (Γ := Γ) N d H B A E T
  generalize later N d H B A E T = S at clocks cut'
  have estimate := TerminalVacuumJacobiExternalStepQuotient.quotient S N d H B A E i j l r a b u v hN hd
    hA step short early late band relative hE hI hJ hL hR cut' clocks
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7)) hN
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hD hE) (unit_positive t) budget estimate

#print axioms quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLocalDerivative
