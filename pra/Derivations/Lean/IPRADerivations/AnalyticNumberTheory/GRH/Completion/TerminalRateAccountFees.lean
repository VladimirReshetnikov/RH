import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateExactFees

/-! Compute the three finite fees after the signed table and the price mesh have been chosen. The observation rates use only the four initial archimedean allowances. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalCorrectedHeight (Price)
open TerminalCorrectedPrice (demandAt)
open TerminalLocalHeight (Chart Budget)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateBudget (padded)
open TerminalRateExactFees (Arch budget paid)
open TerminalRateSchedule (funded)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

def initial (a : Arch) : Budget :=
  ⟨a.covolume,a.short,a.gamma,a.volume,ZT.ofNat zero,ZT.ofNat zero,ZT.ofNat zero,a.gamma,a.volume⟩

def rates (a : Arch) (D k : PTm 1) := TerminalRateBudget.rates (initial a) D k

def demand (z : Chart) (s : SourceData) (r D : PTm 1) :=
  demandAt s z.combined r z.clearing D (z.extent s)

def bill (z : Chart) (s : SourceData) (a : Arch) (D : PTm 1) (p : Price) :=
  padded (budget a z s D p.mesh p.horizon)

theorem payments (z : Chart) (s : SourceData) (a : Arch) (r D : PTm 1) (goal : ZT 1) (p : Price)
    (hm : Γ ⊢[PRAAx] le one z.degree) (hp : Γ ⊢[PRAAx] le one z.power)
    (fund : Γ ⊢[PRAAx] funded s (demand z s r D) (z.extent s) p)
    (pay : Γ ⊢[PRAAx] check s r D one p.divisor p.mesh p.horizon
      ((bill z s a D p).total z.auxiliary) goal p.gain) :
    Γ ⊢[PRAAx] (z.height s (bill z s a D p) D).payments r goal p := by
  unfold funded at fund
  ipra_rcases fund as ⟨hM,hL,fee,hJ,loss,gain⟩
  ipra_rcases paid a z s D p.mesh p.horizon hm hp as ⟨fit,idx,gamma,volume⟩
  exact z.payments s (bill z s a D p) D r goal p hM hL fee hJ loss gain fit pay idx gamma volume

theorem positive (a : Arch) (D k : PTm 1) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (rates a D k).positive :=
  TerminalRateBudget.positive (initial a) D k hd

#print axioms payments
#print axioms positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
