import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedResponseLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPathReadings

/-! A sufficient response-only test for both source tables when
the common entry bound is small enough to charge uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponseReadings

open_ipra
open TerminalGeneratorSchedule (traces)
open TerminalLocalHeight (Budget)
open TerminalRateObservations (Heights prior precision multiplier)
open TerminalRestrictedResponseLabels (reads paths)
open TerminalRestrictedResponseLimit (response paid)
open TerminalRestrictedPayment (size)
open TerminalRestrictedPathLimit (bound)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def tests (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra X : PTm 1) (C : ZT 1) :=
  let u := monus a.columns r
  let x := prior h b D u
  let T := precision a r h b D extra
  let L := response D u a.support h.entries C
  le one h.entries ⋏ le one a.coordinates ⋏ le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
    traces a.generator a.degree h.generator h.gap T ⋏
    TerminalGeneratorFilling.filling a.filling a.rows a.coordinates h.filling ⋏
    size a.classes a.group X ⋏ reads a a.conjugate r T h.entries L x.short ⋏
    reads a a.original r T h.entries L x.short ⋏
    multiplier a.generator a.gamma a.degree T x.gamma ⋏
    multiplier a.generator a.volume a.degree T x.volume

theorem observations (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra X : PTm 1) (C : ZT 1)
    (hD : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] tests a r h b D extra X C) :
    Γ ⊢[PRAAx] TerminalRestrictedPathReadings.tests a r h b D extra X C := by
  let u := monus a.columns r
  let x := prior h b D u
  let T := precision a r h b D extra
  let H := bound D u a.support C
  let R := response D u a.support h.entries C
  dsimp only [tests] at src
  ipra_rcases src as ⟨he,hn,hm,hb,hc,hx,hr,gen,fill,card,left,right,g,v⟩
  have pay := paid D u a.support h.entries C hD hx he
  have l := paths a a.conjugate r T h.entries R H x.short card.andE₁ hn hr pay left
  have t := paths a a.original r T h.entries R H x.short card.andE₁ hn hr pay right
  dsimp only [TerminalRestrictedPathReadings.tests]
  ipra_split! <;> assumption

#print axioms observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponseReadings
