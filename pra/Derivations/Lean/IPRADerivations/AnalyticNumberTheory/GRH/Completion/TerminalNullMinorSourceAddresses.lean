import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceTable

/-! At an addressed site every local column belongs to that site, and
the direction dimensions and scalar parameters are shared. No global right table is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (mField qField nField gField cField sField subst_mField subst_qField subst_nField
  subst_gField subst_cField subst_sField)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def addressedAt (T D Q G C m N s : PTm n) :=
  let t := entry T s
  mField t ≐ m ⋏ qField t ≐ Q ⋏ nField t ≐ N ⋏
    gField t ≐ G ⋏ cField t ≐ C ⋏ belongs (sField t) s (count D s)
ipra_subst addressedAt

def addressed (T D Q G C m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ addressedAt (Syn.shift T) (Syn.shift D) (Syn.shift Q)
    (Syn.shift G) (Syn.shift C) (Syn.shift m) (Syn.shift N) (var 0))
ipra_subst addressed [Syn.subst_shift,Syn.shift_subst]

theorem addressed_coherent (T D Z Q G C m N : PTm n)
    (h : Γ ⊢[PRAAx] addressed T D Q G C m N) :
    Γ ⊢[PRAAx] coherent T D Z Q (table T D Z Q) G C m N := by
  unfold coherent
  ipra_enter [hs] using [subst_table]
  have a := h.allOpen.wk.impE hs
  have b := a.andE₂.andE₂.andE₂
  exact .andI (.andI a.andE₁ (.andI a.andE₂.andE₁ (.andI a.andE₂.andE₂.andE₁
    (.andI b.andE₁ (.andI b.andE₂.andE₁ (.eqRefl _))))))
    (table_agrees _ _ _ _ _ _ _ hs b.andE₂.andE₂)

#print axioms addressed_coherent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
