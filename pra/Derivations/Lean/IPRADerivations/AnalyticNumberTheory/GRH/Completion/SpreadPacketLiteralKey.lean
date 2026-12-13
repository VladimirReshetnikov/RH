import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralAddress

/-! Read the class block, group size and support from the same final key used by the original sampled packet. The three label programs read its inner request. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (sampleKey)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def instruction (k z o a c j : PTm n) :=
  program (fstT (sndT k)) (fstT (sndT (sndT k))) (sndT (sndT (sndT k))) z o a c j
ipra_subst instruction

def seed (θ Z O H : PTm 1) : PTm 3 :=
  instruction (inst1 θ (var 2)) (inst1 Z (var 2)) (inst1 O (var 2))
    (inst1 H (var 2)) (var 0) (var 1)

theorem seed_at (θ Z O H : PTm 1) (W m i K G X c j y : PTm n)
    (key : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i K G X) :
    Γ ⊢[PRAAx] inst3 (seed θ Z O H) c j y ≐
      program K G X (inst1 Z y) (inst1 O y) (inst1 H y) c j := by
  change Γ ⊢[PRAAx] Syn.subst ![c,j,y] (seed θ Z O H) ≐ _
  simp only [seed,subst_instruction,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [key] using [subst_instruction]
  unfold instruction sampleKey
  ipra_rw [snd_pair,snd_pair,fst_pair,fst_pair,snd_pair] using [subst_program]

#print axioms seed_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
