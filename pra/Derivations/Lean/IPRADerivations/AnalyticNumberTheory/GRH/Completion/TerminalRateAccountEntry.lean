import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountSide

/-! Bound each scalar by the height of the polynomial at its wrapped library address. Other entries still contribute to the common grid but no longer to this scalar bound. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalGeneratorProjection (source)
open TerminalLatticeSample (admissible get pool pool_at height limit limit_at mesh mesh_at source_data transport_source)
open TerminalLatticeSource (observed)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def entrySize (a : Data 1) (L i : PTm 1) :=
  height a.generator (entry L (rem i (succ (length L)))) a.degree

theorem entry_le (a : Data 1) (L i : PTm 1) :
    Γ ⊢[PRAAx] le (entrySize a L i) (limit a.generator a.degree L) :=
  limit_at _ _ _ _ (div_mod_at (x := i) (.eqRefl (succ (length L)))).andE₂

theorem entry_source (a : Data 1) (L T u i : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a) (ht : Γ ⊢[PRAAx] le one T)
    (hu : Γ ⊢[PRAAx] le (mesh a.generator a.degree L T) u) :
    Γ ⊢[PRAAx] source (observed a.generator a.degree u) a.degree T (entrySize a L i)
      (get (pool a.generator a.degree L u) i) := by
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have hi := (div_mod_at (Γ := Γ) (x := i) (.eqRefl (succ (length L)))).andE₂
  exact transport_source (pool_at _ _ _ _ _) (source_data _ _ _ _ _ _ hm int rank ht
    (le_trans (mesh_at _ _ _ _ _ hi) hu) (le_refl _))

#print axioms entry_le
#print axioms entry_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
