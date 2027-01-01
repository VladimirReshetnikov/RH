import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOperatorStart

/-! # Read the initial width and keep both selectors in range

The total source width is positive, hence each factor in the
class and residue count is positive. Reduction leaves a valid
index unchanged. Only the width at level zero is replaced. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_zero select_one subst_select)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (labelReader label_read observationInput info)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

theorem digit_sizes (basic : Γ ⊢[PRAAx] w.basicData) (shape : Γ ⊢[PRAAx] w.sourceShape S t D) :
    Γ ⊢[PRAAx] le one w.src.classes ⋏ le one (w.repeats S t D) := by
  dsimp only [basicData] at basic
  dsimp only [sourceShape] at shape
  ipra_rcases basic as ⟨_,_,_,_,_,hw⟩
  ipra_rcases shape as ⟨_,_,_,_,eq,_⟩
  have pair := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) eq hw)
  exact .andI (OrderTactics.one_le_of_mul_right pair) (OrderTactics.one_le_of_mul_left pair)

def reduced (g : PTm 2) (c : PTm 1) := rem g (Syn.shift c)

theorem reduced_at (g : PTm 2) (l c : PTm 1) :
    inst2 (reduced g c) l (var 0) = rem (inst2 g l (var 0)) c := by
  simp only [reduced,inst2,rem,subst_ap2,subst_shift_unary]

theorem reduced_valid (g : PTm 2) (l c : PTm 1) (h : Γ ⊢[PRAAx] lt (inst2 g l (var 0)) c) :
    Γ ⊢[PRAAx] inst2 (reduced g c) l (var 0) ≐ inst2 g l (var 0) := by
  rw [reduced_at]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ _) h)) h).andE₂

theorem reduced_digits {M : PRAModel} {z : M.V} (R g u : PTm 2)
    (basic : w.basicData ∈ theory M z) (shape : w.sourceShape S t D ∈ theory M z) :
    w.digits S t D M z R (reduced g w.src.classes) (reduced u (w.repeats S t D)) := by
  intro l _
  rw [reduced_at,reduced_at]
  ipra_derive [basic,shape]
  have size := w.digit_sizes S t D basic shape
  exact .andI (div_mod_at (Common.pos_of_one_le size.andE₁)).andE₂
    (div_mod_at (Common.pos_of_one_le size.andE₂)).andE₂

def sized (s : Family) : Family :=
  let initial := labelReader (Syn.shift w.sourceWidth)
  {s with program := {s.program with dim := select (sg (var 0)) initial s.program.dim}}

theorem sized_zero (s : Family) (d : Data 1) (A T τ a W J E y i j h U : PTm 1) :
    Γ ⊢[PRAAx] (w.sized s).program.width
      (observationInput τ a W J E y i j h U (info d A T (var 0))) zero ≐ w.sourceWidth := by
  have e := label_read (Γ := Γ) d A T τ a W J E y i j h U (var 0) zero (Syn.shift w.sourceWidth)
  have fixed : inst2 (Syn.shift w.sourceWidth) zero (var 0) = w.sourceWidth := subst_shift_unary _ _
  rw [fixed] at e
  simp only [sized,TerminalLiftKernel.Program.width,inst2,subst_select,sg,Syn.subst_var,
    Matrix.cons_val_zero,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]
  exact (select_zero _ _ _ sg_zero).eqTrans e

theorem sized_succ (s : Family) (x i : PTm 1) :
    Γ ⊢[PRAAx] (w.sized s).program.width x (succ i) ≐ s.program.width x (succ i) := by
  simp only [sized,TerminalLiftKernel.Program.width,inst2,subst_select,sg,Syn.subst_var,
    Matrix.cons_val_zero,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]
  exact select_one _ _ _ (sg_succ i)

#print axioms digit_sizes
#print axioms reduced_at
#print axioms reduced_valid
#print axioms reduced_digits
#print axioms sized_zero
#print axioms sized_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
