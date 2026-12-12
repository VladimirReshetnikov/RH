import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiJointQuotientSchedule

/-! The native signed difference quotient at the computed shared
observation. Only physical step and late point-name guards remain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComputedNameQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiGaugeNameQuotient (quotient_from_names valueAccuracy)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiJointQuotientSchedule (schedule paid)
open TerminalVacuumJacobiOriginApartUniform (cap)
open TerminalVacuumJacobiSignedGeometry (displacement size)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quotient (N d H B A E i j l : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hA : Γ ⊢[PRAAx] le one A)
    (step : Γ ⊢[PRAAx] le one (size u v)) (short : Γ ⊢[PRAAx] lt (zabs v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (relative : Γ ⊢[PRAAx] le N (A*size u v)) (hE : Γ ⊢[PRAAx] le one E)
    (hI : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit i))
    (hJ : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit j)) (hL : Γ ⊢[PRAAx] le E (unit l))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ (schedule N d H B A E).lastMode)*size u v) N) :
    let S := schedule N d H B A E
    let X := ap2 TerminalVacuumJacobiGaugeValueName.nameF i (TerminalVacuumJacobiGaugeValueName.data N d H a b)
    let Y := ap2 TerminalVacuumJacobiGaugeValueName.nameF j (TerminalVacuumJacobiGaugeValueName.data N d H (a+u) (b+v))
    let D := ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b)
    let R := (num 4*(cap d*errorCap d B))*size u v
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d S.coefficient N u v)) (qsub Y X))
      D (R*E+two*(num 7*N)) ((num 7*N)*E) := by
  intro S X Y D R
  have clocks := paid (Γ := Γ) N d H B A E
  ipra_obtain ⟨values,derivative,high,hp,hh,hq,qTail⟩ := clocks
  exact quotient_from_names S.phase S.radial S.originPhase S.originRadial N d S.coefficient H B
    S.lastMode S.originIndex A E i j l a b u v hN hd hA step short early late band
    hp hh hq qTail values.andE₂.andE₂.andE₁ values.andE₂.andE₂.andE₂ small high relative hE hI hJ hL values derivative

#print axioms quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComputedNameQuotient
