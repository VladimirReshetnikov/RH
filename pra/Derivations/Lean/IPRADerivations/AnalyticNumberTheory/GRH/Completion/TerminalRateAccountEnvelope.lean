import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameSizes

/-! A sufficient price for all four comparisons, fixed from the marking and the scalar library alone. The producer may use smaller prices by checking observations directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open PolynomialBisection (zle_refl)
open TerminalGeneratorFilling (filling)
open TerminalLatticeSample (admissible requested combinedGrid primaryChecks)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def envelope (a : Data 1) (L K D S q l : PTm 1) : Arch :=
  quote D S q l (expense D (sizeAt a L K))
    (expense D (entrySize a L a.gamma)) (expense D (entrySize a L a.volume))

theorem estimates (g : Generated M x) (a : Data 1) (L r K J V u D S q l : PTm 1)
    (uses : Uses (theory M x) Γ)
    (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hx : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K) (hd : Γ ⊢[PRAAx] le one D) :
    let e := envelope a L K D S q l
    let z := rates e D a.columns
    let b := margins e D a.columns K
    (Γ ⊢[PRAAx] le (combinedGrid a L r z b J V) u) →
    primaryChecks a L r z b S q l u ∈ theory M x := by
  intro e z b hu
  have h₁ := le_trans (le_add_left _ _) hu
  have h₂ := le_trans (le_add_right _ _) hu
  have pay : observations a L r u D K e ∈ theory M x := by
    have single := entry_source (Γ := Γ) a L (requested a L r z b) u
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    · exact side g {a with original := a.conjugate} L r K J V u D e.covolume uses
        ha hb hx hr hf h₁ hd (zle_refl _)
    · exact side g a L r K J V u D e.covolume uses ha hb hx hr hf h₁ hd (zle_refl _)
    · exact close (maximal M x) uses (multiplier _ _ _ _ _ D a.columns hd e.gamma
        (zle_refl _) (single a.gamma ha (Common.one_le_succ _) h₂))
    · exact close (maximal M x) uses (multiplier _ _ _ _ _ D a.columns hd e.volume
        (zle_refl _) (single a.volume ha (Common.one_le_succ _) h₂))
  have hh : Uses (theory M x) (observations a L r u D K e :: Γ) := by
    simpa only [Uses,List.forall_mem_cons] using And.intro pay uses
  exact close (maximal M x) hh (primary a L r u D K S q l e.covolume e.gamma e.volume hd.wk .hyp0)

#print axioms estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
