import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPayment

/-! Use the unprojected chain estimates on both lists of source
coordinates. The trace precision and the two multiplier checks use
exactly the same prior budget as the determinant receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedReadings

open_ipra
open TerminalGeneratorSchedule (traces)
open TerminalLocalHeight (Budget)
open TerminalRateObservations (Heights readings prior precision multiplier)
open TerminalRestrictedGram (reads supplied price)
open TerminalRestrictedPayment (size limit priced)
open TerminalRestrictedRate (rate)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def tests (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra X : PTm 1) (C : ZT 1) :=
  let u := monus a.columns r
  let x := prior h b D u
  let T := precision a r h b D extra
  let L := limit D u C
  le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
    traces a.generator a.degree h.generator h.gap T ⋏
    TerminalGeneratorFilling.filling a.filling a.rows a.coordinates h.filling ⋏
    size a.classes a.group X ⋏ reads a a.conjugate r T h.entries L x.short ⋏
    reads a a.original r T h.entries L x.short ⋏
    multiplier a.generator a.gamma a.degree T x.gamma ⋏
    multiplier a.generator a.volume a.degree T x.volume

theorem observations (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra X : PTm 1) (C : ZT 1)
    (cov : b.covolume = rate r D X C)
    (hD : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] tests a r h b D extra X C) :
    Γ ⊢[PRAAx] readings a r h b D extra := by
  let u := monus a.columns r
  let x := prior h b D u
  let T := precision a r h b D extra
  let L := limit D u C
  dsimp only [tests] at src
  ipra_rcases src as ⟨hm,hb,hc,hx,hr,gen,fill,card,left,right,g,v⟩
  have charge : Γ ⊢[PRAAx] price a.classes a.group r L x.selected := by
    dsimp only [x,prior]
    rw [cov]
    exact priced a.classes a.group r D X u C hD hc card
  have l := supplied a a.conjugate r T h.entries L x.short x.selected hb hr charge left
  have t := supplied a a.original r T h.entries L x.short x.selected hb hr charge right
  dsimp only [readings]
  ipra_split! <;> assumption

#print axioms observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedReadings
