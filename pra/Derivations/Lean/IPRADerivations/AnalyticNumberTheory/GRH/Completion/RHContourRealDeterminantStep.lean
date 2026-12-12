import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyPropagation

/-! Read the determinant's next closed-form margin from the current
root-logarithm estimate. This local implication can be used inside
the joint observation and margin induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealDeterminantStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open MarginFamilyPropagation (familyTable familyMesh familyLogStage rootLogStage
  transferNum transferDen transfer_num_at transfer_den_at family_step cap_program_at)
open MarginFamilyStep (family_log_against_roots)
open MarginFamilyTable (nonemptyBlocks degreeSum)
open MarginStepClosedForm (closedNum closedDen closed_decay_stage)
open MarginStepInduction (marginAt allBelow all_below_at)
open MarginStepPropagation (tableValue)
open MarginStepTable (log_bound_transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_at (inner innerR : PR 2) (c : PTm 2) (outer y N A E Ee Ek Gn Gd : PTm 1)
    (h i x : PTm n)
    (hE : Γ ⊢[PRAAx] le one (inst1 E x)) (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (roots : Γ ⊢[PRAAx] rootLogStage inner innerR c (inst1 outer x) (inst1 y x)
      (inst1 N x) h (inst1 Ee x) (inst1 Ek x) (inst1 Gn x) (inst1 Gd x) i x) :
    Γ ⊢[PRAAx] familyLogStage inner c (inst1 outer x) (inst1 y x) (inst1 N x) h
      (inst1 (transferNum N A E Ee Ek Gn Gd) x) (inst1 (transferDen E Ek Gd) x) i x := by
  rw [transfer_num_at, transfer_den_at]
  unfold familyLogStage
  exact log_bound_transfer _ _ _ _ _ _ _ _ _ hE hEk hh
    (family_log_against_roots inner innerR _ _ _ _ _ _ hEk roots.andE₁) roots.andE₂

/-- Advance the exact closed margin program by one node, given the
root-sum estimate and the table approximation at the current node. -/
theorem advance (inner innerR : PR 2) (c : PTm 2)
    (outer y N a D Gn Gd Dc A E M Ee Ek : PTm 1) (h i x : PTm n) :
    let Num := transferNum N A E Ee Ek Gn Gd
    let Den := transferDen E Ek Gd
    let f := tableValue (familyTable inner outer y N) c
    let μ := closedNum a D Num Den Dc A E (pw M N)
    let δ := closedDen D Den E
    (Γ ⊢[PRAAx] nonemptyBlocks inner (inst1 outer x) (inst1 y x) (inst1 N x)) →
    (Γ ⊢[PRAAx] le one (degreeSum inner (inst1 outer x) (inst1 y x) (inst1 N x))) →
    (Γ ⊢[PRAAx] le one (inst1 Dc x)) →
    (Γ ⊢[PRAAx] le one (inst1 E x)) →
    (Γ ⊢[PRAAx] le one (inst1 A x)) →
    (Γ ⊢[PRAAx] le one (inst1 M x)) →
    (Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x)) →
    (Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x)) →
    (Γ ⊢[PRAAx] le one (inst1 D x)) →
    (Γ ⊢[PRAAx] le one (inst1 Ek x)) →
    (Γ ⊢[PRAAx] le one (inst1 Den x)) →
    (Γ ⊢[PRAAx] le (inst1 Num x) (inst1 Den x)) →
    (Γ ⊢[PRAAx] familyMesh inner c (inst1 outer x) (inst1 y x) (inst1 N x) h
      (inst1 Dc x) (inst1 M x) i x) →
    (Γ ⊢[PRAAx] rootLogStage inner innerR c (inst1 outer x) (inst1 y x) (inst1 N x) h
      (inst1 Ee x) (inst1 Ek x) (inst1 Gn x) (inst1 Gd x) i x) →
    (Γ ⊢[PRAAx] allBelow f μ δ i x) →
    (Γ ⊢[PRAAx] marginAt f μ δ (succ i) x) := by
  intro Num Den f μ δ ne hd hDc hE hA hM hh hhalf hD hEk hDen hG mesh roots prior
  exact family_step inner c μ δ outer y N h _ _ _ _ _ _ i x ne hd hDc hE hA hM hh hhalf hDen hG mesh
    (cap_program_at M N x ▸ closed_decay_stage a D Num Den Dc A E (pw M N) i x hD hDen hE hG)
    (log_at inner innerR c outer y N A E Ee Ek Gn Gd h i x hE hEk hh roots)
    (all_below_at f μ δ i x i prior (le_refl _))

#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealDeterminantStep
