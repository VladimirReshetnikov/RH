import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherence

/-! Construct a single right matrix table by reading each site at its
own address. Other entries of its local table are irrelevant. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableBody : PTm 2 :=
  let t := var 1
  let a := var 0
  entry (rightTable (fstT t) (fstT (sndT t)) (sndT (sndT t)) a) a

def table (T D Z Q : PTm n) := sequence tableBody Q (pairT T (pairT D Z))
ipra_subst table

theorem table_at (T D Z Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (table T D Z Q) s ≐ entry (rightTable T D Z s) s := by
  refine (sequence_decode tableBody hs).eqTrans ?_
  ipra_eval [tableBody,subst_rightTable,subst_entry]

def belongs (S s r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ entry (Syn.shift S) (var 0) ≐ Syn.shift s)
ipra_subst belongs [Syn.subst_shift,Syn.shift_subst]

theorem table_agrees (T D Z Q S s r : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (h : Γ ⊢[PRAAx] belongs S s r) :
    Γ ⊢[PRAAx] onSites (rightTable T D Z s) (table T D Z Q) S r := by
  unfold onSites
  ipra_enter [hj] with [hs] using [subst_rightTable,subst_table,subst_entry]
  have e := h.allOpen.wk.impE hj
  exact (entry_congr (.eqRefl _) e).eqTrans ((table_at _ _ _ _ _ hs).eqSymm.eqTrans
    (entry_congr (.eqRefl _) e.eqSymm))

#print axioms table_at
#print axioms table_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
