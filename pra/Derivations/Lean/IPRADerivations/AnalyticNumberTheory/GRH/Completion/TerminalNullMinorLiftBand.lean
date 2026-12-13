import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftCoordinate

/-! Read the actual product of retained vectors as a product over the
site table used by the coordinate projection theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def vectors (H v : PTm 1) :=
  table a.p a.degree H a.J a.spacing a.records a.fullBase v a.Q

theorem retained_band (g : Generated M x) (H v : PTm 1) :
    (bandProduct a.p a.degree a.S H (vectors a H v) a.Q ≐ a.retainedProduct H v) ∈ theory M x := by
  have point : Fm.all (lt (var 0) (Syn.shift a.Q) ⟶
      inst2 bandEntry (var 0) (Syn.shift (vectors a H v)) ≐
        inst2 (a.retainedBody H v) (var 0) (Syn.shift (var 0 : PTm 1))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro s hs
    change lt s a.Q ∈ theory M x at hs
    rw [a.retained_body_at]
    have ctx := prepend hs (by simp [Uses] : Uses (theory M x) [])
    change (inst2 bandEntry s (vectors a H v) ≐ cell a.p a.degree H a.J a.spacing
      a.records a.fullBase v s) ∈ theory M x
    apply close (maximal M x) ctx
    simp only [bandEntry,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact table_at a.p a.degree H a.J a.spacing a.records a.fullBase v a.Q s (item ctx 0)
  have use := prepend point (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) use
  apply HeckeColengthResidueAlgebra.product_fold_congr_bounded bandEntry (a.retainedBody H v)
  exact item use 0

#print axioms retained_band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
