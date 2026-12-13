import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLocalStepBudget

/-! A dyadic neighborhood in the open damped chart pays both the
derivative estimate and the distance to its vertical boundary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiInteriorNeighborhood

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Division (lt_mul_succ_quo)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_tri subst_zabs)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiLocalStepBudget (neighborhood)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundaryBits (N H : PTm n) (b : ZT n) :=
  binaryLength (succ (quo N (monus H (zabs b))))

def radiusBits (N d H B t : PTm n) (b : ZT n) :=
  neighborhood d B t+boundaryBits N H b

private theorem positive_margin (H : PTm n) (b : ZT n) (inside : Γ ⊢[PRAAx] lt (zabs b) H) :
    Γ ⊢[PRAAx] le one (monus H (zabs b)) := by
  let m := monus H (zabs b)
  have read : Γ ⊢[PRAAx] H ≐ zabs b+m := eq_add_of_le (le_of_lt inside)
  have shifted : Γ ⊢[PRAAx] le (one+zabs b) (m+zabs b) :=
    le_congr ((succ_eq_add_one _).eqTrans (add_comm _ _)) (read.eqTrans (add_comm _ _)) inside
  exact le_of_add_le_add_right shifted

/-- The physical radius is chosen from the actual coordinate margin,
so a sufficiently small shift remains within the damped domain. -/
theorem paid (N d H B t : PTm n) (b u v : ZT n)
    (inside : Γ ⊢[PRAAx] lt (zabs b) H)
    (small : Γ ⊢[PRAAx] le (unit (radiusBits N d H B t b)*size u v) N) :
    Γ ⊢[PRAAx] le (unit (neighborhood d B t)*size u v) N ⋏ le (zabs (b+v)) H := by
  let m := monus H (zabs b)
  let h := boundaryBits N H b
  let A := unit h
  have hm := positive_margin H b inside
  have form := Common.pos_of_one_le' m hm
  have raw := lt_mul_succ_quo (x := N) form
  have upper : Γ ⊢[PRAAx] le (succ (quo N m)) A := (binary_length_correct _).andE₁
  have cmp : Γ ⊢[PRAAx] le N (A*m) :=
    le_trans (le_of_lt raw) (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left m upper))
  have cost : Γ ⊢[PRAAx] le (A*size u v) N :=
    le_trans (mul_le_mul_right _ (unit_monotone (le_add_left _ _))) small
  have localSize : Γ ⊢[PRAAx] le (size u v) m := mul_le_cancel_at (Common.pos_of_one_le (unit_positive h))
    (le_trans cost cmp)
  have vBound : Γ ⊢[PRAAx] le (zabs v) m := le_trans (le_add_left _ _) localSize
  have eq : Γ ⊢[PRAAx] H ≐ zabs b+m := eq_add_of_le (le_of_lt inside)
  have near : Γ ⊢[PRAAx] le (zabs (b+v)) (zabs b+zabs v) := zabs_tri (ZT.toZ_add _ _)
  have out := le_trans near (le_congr (.eqRefl _) eq.eqSymm (add_le_add_left _ vBound))
  exact .andI (le_trans (mul_le_mul_right _ (unit_monotone (le_add_right _ _))) small) out

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiInteriorNeighborhood
