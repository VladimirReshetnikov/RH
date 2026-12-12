import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedReadings

/-! Use the two coefficient sums to bound the unprojected
chain energies at all original samples. The response rate depends
on the exponent budget for the mass, never the support count. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMassReadings

open_ipra
open TerminalGeneratorSchedule (traces)
open TerminalLocalHeight (Budget)
open TerminalRateObservations (Heights prior precision multiplier)
open TerminalRestrictedMassLabels (reads chains)
open TerminalRestrictedMassPrice (mass response priced)
open TerminalRestrictedPayment (size limit)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def tests (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra X Y : PTm 1) (C : ZT 1) :=
  let u := monus a.columns r
  let x := prior h b D u
  let T := precision a r h b D extra
  let W := mass D u Y
  let L := response D u Y C
  le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
    traces a.generator a.degree h.generator h.gap T ⋏
    TerminalGeneratorFilling.filling a.filling a.rows a.coordinates h.filling ⋏
    size a.classes a.group X ⋏ reads a a.conjugate r T h.entries W L x.short ⋏
    reads a a.original r T h.entries W L x.short ⋏
    multiplier a.generator a.gamma a.degree T x.gamma ⋏
    multiplier a.generator a.volume a.degree T x.volume

theorem observations (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra X Y : PTm 1) (C : ZT 1)
    (hD : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] tests a r h b D extra X Y C) :
    Γ ⊢[PRAAx] TerminalRestrictedReadings.tests a r h b D extra X C := by
  let u := monus a.columns r
  let x := prior h b D u
  let T := precision a r h b D extra
  let W := mass D u Y
  let H := response D u Y C
  let L := limit D u C
  dsimp only [tests] at src
  ipra_rcases src as ⟨hm,hb,hc,hx,hr,gen,fill,card,left,right,g,v⟩
  have pay := priced D u Y C hD
  have l := chains a a.conjugate r T h.entries W H L x.short pay left
  have t := chains a a.original r T h.entries W H L x.short pay right
  dsimp only [TerminalRestrictedReadings.tests]
  ipra_split! <;> assumption

#print axioms observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMassReadings
