import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionResidues

/-! Read the prime and matrix dimensions once from the packet request. The three primitive recursive programs perform right multiplication, left division and recovery of the divided label. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadSingular (field survivors)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (p N s : PTm n) := pairT p (pairT N s)
ipra_subst params

def shiftClass (ρ : PTm 1) : PTm 2 :=
  let x := inst1 ρ (sndT (var 1))
  times (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 0) (fstT (var 1))

def difference (ρ : PTm 1) : PTm 2 :=
  let x := inst1 ρ (sndT (var 1))
  divide (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT (var 1)) (var 0)

def recoverLabel (ρ : PTm 1) : PTm 2 :=
  let x := inst1 ρ (sndT (var 1))
  times (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT (var 1)) (var 0)

theorem shift_at (ρ : PTm 1) (p N s i g y : PTm n) (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) :
    Γ ⊢[PRAAx] inst2 (shiftClass ρ) i (pairT g y) ≐ times p N s i g := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g y] (shiftClass ρ) ≐ _
  simp only [shiftClass,subst_times,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair g y,snd_pair g y,h] using [subst_times,subst_inst1]
  ipra_eval [params,subst_times]

theorem difference_at (ρ : PTm 1) (p N s g i y : PTm n) (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) :
    Γ ⊢[PRAAx] inst2 (difference ρ) i (pairT g y) ≐ divide p N s g i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g y] (difference ρ) ≐ _
  simp only [difference,subst_divide,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair g y,snd_pair g y,h] using [subst_divide,subst_inst1]
  ipra_eval [params,subst_divide]

theorem recover_at (ρ : PTm 1) (p N s g i y : PTm n) (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) :
    Γ ⊢[PRAAx] inst2 (recoverLabel ρ) i (pairT g y) ≐ times p N s g i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g y] (recoverLabel ρ) ≐ _
  simp only [recoverLabel,subst_times,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair g y,snd_pair g y,h] using [subst_times,subst_inst1]
  ipra_eval [params,subst_times]

#print axioms shift_at
#print axioms difference_at
#print axioms recover_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
