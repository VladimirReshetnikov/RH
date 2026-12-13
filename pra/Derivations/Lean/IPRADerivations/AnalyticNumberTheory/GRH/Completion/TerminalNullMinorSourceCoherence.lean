import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceLocality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceLayout

/-! Only addresses actually read by the local slot selectors need agree
with the global table. The local radices and right evaluation points may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (eField mField qField sField subst_eField subst_mField subst_qField subst_sField)
open MinorSite (radix subst_radix count subst_count siteValues subst_siteValues)
open MinorAxis (setup setup_at vField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightTable (T D Z s : PTm n) :=
  let t := entry T s
  siteValues (eField t) (radix D s) (mField t) (qField t) (entry Z s)
ipra_subst rightTable

def coherentAt (T D Z Q Y G C m N s : PTm n) :=
  let A := rightTable T D Z s
  sharedAt (entry T s) (radix D s) (entry Z s) A G C m Q N ⋏
    onSites A Y (sField (entry T s)) (count D s)
ipra_subst coherentAt

def coherent (T D Z Q Y G C m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ coherentAt (Syn.shift T) (Syn.shift D) (Syn.shift Z)
    (Syn.shift Q) (Syn.shift Y) (Syn.shift G) (Syn.shift C) (Syn.shift m) (Syn.shift N) (var 0))
ipra_subst coherent [Syn.subst_shift,Syn.shift_subst]

theorem coherent_at (T D Z Q Y G C m N s : PTm n)
    (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] coherentAt T D Z Q Y G C m N s := by
  ipra_elim h at s with [hs] using [coherent,subst_coherentAt]

theorem coherent_local (T D Z Q Y G C m N s : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] slotLayout Q N (sField (entry T s)) (vField (entry T s)) (count D s) := by
  have e := (coherent_at _ _ _ _ _ _ _ _ _ _ h hs).andE₁.andE₂
  ipra_rw [e.andE₁.eqSymm,e.andE₂.andE₁.eqSymm] using [subst_slotLayout]
  exact (setup_at _ _ _ _ a hs).andE₁

#print axioms coherent_at
#print axioms coherent_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
