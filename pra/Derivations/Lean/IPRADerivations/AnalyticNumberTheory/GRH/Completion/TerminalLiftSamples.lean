import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSettled
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassReadings

/-! Original and conjugate packets can use independent matrix
programs. The same settled column price covers both tables. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples

open_ipra
open TerminalGeneratorSchedule (traces)
open TerminalLiftKernel.Program (allowance)
open TerminalLiftPayload (Family)
open TerminalLiftSettled (Price)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalRateObservations (Heights prior precision multiplier)
open TerminalRestrictedMassPrice (mass response)
open TerminalRestrictedPayment (size)
open TerminalTraceGram (Data)

structure Programs where
  conjugate : Family
  original : Family
  left : PTm 1
  right : PTm 1

variable {Γ : List (Fm PTm 1)}

def side (s : Family) (v : PTm 1) (p : Price) (a : Data 1) (A r T E L : PTm 1) :=
  let u := monus a.columns r
  let J := scale p.H u
  s.reads a A r T E (mass p.H u p.Y) L p.y v p.k p.x J (p.E*p.F)
    (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))

theorem measured (s : Family) (v : PTm 1) (p : Price) (a : Data 1) (A r T E L : PTm 1)
    (paid : Γ ⊢[PRAAx] p.paid (monus a.columns r))
    (localRows : Γ ⊢[PRAAx] side s v p a A r T E L) :
    let u := monus a.columns r
    Γ ⊢[PRAAx] TerminalRestrictedMassLabels.reads a A r T E (mass p.H u p.Y)
      (response p.H u p.Y p.rate) L := by
  intro u
  exact s.observations a A r T E (mass p.H u p.Y) L p.y v p.k p.x (scale p.H u) (p.E*p.F)
    (p.input u) (p.output u) (allowance p.H u p.Y p.rate) paid.andE₂ localRows

variable (s : Programs) (p : Price) (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (extra : PTm 1)

def tests :=
  let x := prior h b p.H (monus a.columns r)
  let T := precision a r h b p.H extra
  le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
    traces a.generator a.degree h.generator h.gap T ⋏
    TerminalGeneratorFilling.filling a.filling a.rows a.coordinates h.filling ⋏
    size a.classes a.group (pw p.x (num 99)) ⋏
    side s.conjugate s.left p a a.conjugate r T h.entries x.short ⋏
    side s.original s.right p a a.original r T h.entries x.short ⋏
    multiplier a.generator a.gamma a.degree T x.gamma ⋏
    multiplier a.generator a.volume a.degree T x.volume

theorem mass_tests (paid : Γ ⊢[PRAAx] p.paid (monus a.columns r))
    (src : Γ ⊢[PRAAx] tests s p a r h b extra) :
    Γ ⊢[PRAAx] TerminalRestrictedMassReadings.tests a r h b p.H extra (pw p.x (num 99)) p.Y p.rate := by
  let x := prior h b p.H (monus a.columns r)
  let T := precision a r h b p.H extra
  dsimp only [tests] at src
  ipra_rcases src as ⟨hm,hb,hc,hx,hr,gen,fill,card,left,right,g,v⟩
  have l := measured s.conjugate s.left p a a.conjugate r T h.entries x.short paid left
  have t := measured s.original s.right p a a.original r T h.entries x.short paid right
  dsimp only [TerminalRestrictedMassReadings.tests]
  ipra_split! <;> assumption

#print axioms measured
#print axioms mass_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples
