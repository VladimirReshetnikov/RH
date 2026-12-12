import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSmallStep

/-! A neighborhood at a chosen dyadic derivative accuracy pays both
the adaptive Fourier sampling cutoff and the local quotient remainder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLocalStepBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiJointQuotientSchedule (schedule)
open TerminalVacuumJacobiOriginApartUniform (cap)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumJacobiSmallStep (threshold reserve)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accuracy (t : PTm n) := num 4*unit t

def remainderCost (d B : PTm n) := num 4*(cap d*errorCap d B)

def neighborhood (d B t : PTm n) :=
  threshold d B (accuracy t)+binaryLength (remainderCost d B*accuracy t)

/-- At the computed physical neighborhood, the same intrinsic step
pays the original signed Taylor cutoff and the one-unit final error. -/
theorem paid (N d H B t : PTm n) (u v : ZT n)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (neighborhood d B t)*size u v) N) :
    let m := size u v
    let A := reserve N m
    let E := accuracy t
    let R := remainderCost d B*m
    Γ ⊢[PRAAx] le one A ⋏ le N (A*m) ⋏ lt (zabs v) N ⋏
      le (extent d*maxFrequency B (succ (schedule N d H B A E).lastMode)*m) N ⋏
      le ((R*E+num 3*(num 7*N))*unit t) (one*((num 7*N)*E)) := by
  intro m A E R
  let T := neighborhood d B t
  let C := remainderCost d B
  let D := num 7*N
  have earlier : Γ ⊢[PRAAx] le (unit (threshold d B E)*m) N :=
    le_trans (mul_le_mul_right m (unit_monotone (le_add_right _ _))) small
  have geom := TerminalVacuumJacobiSmallStep.paid N d H B E u v step earlier
  have floor : Γ ⊢[PRAAx] le (binaryLength (C*E)) T := le_add_left _ _
  have charged := le_trans (binary_length_correct (C*E)).andE₁ (unit_monotone floor)
  have stepChecked : Γ ⊢[PRAAx] le (R*E) N :=
    le_trans (le_congr (by unfold R C; ipra_ring) (.eqRefl _) (mul_le_mul_right m charged)) small
  have hD : Γ ⊢[PRAAx] le N D := by unfold D; ipra_le!
  have budget : Γ ⊢[PRAAx] le (R*E+num 3*D) (num 4*D) := by
    ipra_le sl (le_trans stepChecked hD)
  have paid : Γ ⊢[PRAAx] le ((R*E+num 3*D)*unit t) (one*(D*E)) :=
    le_congr (.eqRefl _) (by unfold E accuracy; ipra_ring) (mul_le_mul_right _ budget)
  exact .andI geom.andE₁ (.andI geom.andE₂.andE₁ (.andI geom.andE₂.andE₂.andE₁ (.andI geom.andE₂.andE₂.andE₂ paid)))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLocalStepBudget
