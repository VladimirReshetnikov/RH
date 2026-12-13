import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedColumn

/-! A single site program reads the full retained word as a parameter.
The folded product agrees with the term specialized to that word. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork 1) (H : PTm 1)

def FamilyNetwork.scanRetained : PTm 2 :=
  let z := sndT (var 1)
  retainedCell (inst1 a.p z) (inst1 a.degree z) (inst1 H z) (inst1 a.J z)
    (inst1 a.spacing z) (inst1 a.fullBase z) (inst1 a.records z) (fstT (var 1)) (var 0)

theorem FamilyNetwork.scan_retained_at (v : PTm 1) (s x : PTm n) :
    Γ ⊢[PRAAx] inst2 (a.scanRetained H) s (pairT (inst1 v x) x) ≐
      inst2 (a.retainedBody H v) s x := by
  simp only [scanRetained,retainedBody,inst2,subst_retainedCell,subst_inst1,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair (inst1 v x) x,snd_pair (inst1 v x) x] using [subst_retainedCell,subst_inst1]

theorem FamilyNetwork.scan_retained_eq {Δ : List (Fm PTm 1)} (v : PTm 1) :
    Δ ⊢[PRAAx] liftedProduct (a.scanRetained H) a.p a.degree a.S H a.Q (pairT v (var 0)) ≐
      a.retainedProduct H v := by
  apply HeckeColengthResidueAlgebra.product_fold_congr_bounded (a.scanRetained H) (a.retainedBody H v)
  ipra_enter [_hs] using [subst_pairT]
  have sh : inst1 v (var 1 : PTm 2) = Syn.shift v := by
    unfold inst1 Syn.shift
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  change _ ⊢[PRAAx] inst2 (a.scanRetained H) (var 0) (pairT (Syn.shift v) (var 1)) ≐ _
  rw [← sh]
  exact a.scan_retained_at H v (var 0) (var 1)

#print axioms FamilyNetwork.scan_retained_at
#print axioms FamilyNetwork.scan_retained_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
