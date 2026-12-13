import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearCoordinate

/-! Multiply every coefficient and every evaluated column by a fixed lifted element. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twist (p F S H A : PTm 1) (B : PTm 3) : PTm 3 :=
  let x := var 2
  liftMul (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 A x) B

def twisted (p F S H A : PTm 1) (X : PTm 2) : PTm 2 :=
  let x := var 1
  liftMul (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 A x) X

theorem twist_at (p F S H A : PTm 1) (B : PTm 3) (i j x : PTm n) :
    inst3 (twist p F S H A B) i j x =
      liftMul (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 A x) (inst3 B i j x) := by
  simp only [twist,inst3,subst_liftMul,subst_inst1,Syn.subst_var,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem twisted_at (p F S H A : PTm 1) (X : PTm 2) (i x : PTm n) :
    inst2 (twisted p F S H A X) i x =
      liftMul (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 A x) (inst2 X i x) := by
  simp only [twisted,inst2,subst_liftMul,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

#print axioms twist_at
#print axioms twisted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
