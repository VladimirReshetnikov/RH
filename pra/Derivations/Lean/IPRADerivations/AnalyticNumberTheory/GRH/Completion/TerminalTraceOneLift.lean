import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSamples

/-! Set the global multipliers to the canonical unit packet. Once
their assigned archimedean allowances are nonnegative, only the two
theta tables need to be observed in addition to the generator.
The same generator precision certifies the required Hankel rank. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open TerminalGeneratorRank (certified)
open TerminalGeneratorSchedule (traces)
open TerminalLiftSamples (Programs side tests)
open TerminalLiftSettled (Price)
open TerminalLocalHeight (Budget)
open TerminalRateObservations (Heights prior precision)
open TerminalRestrictedPayment (size)
open TerminalTraceGenerator (regular)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def units (a : Data 1) := { a with gamma := packet a.degree, volume := packet a.degree }

variable (s : Programs) (p : Price) (a : Data 1) (r : PTm 1)
  (h : Heights) (b : Budget) (extra : PTm 1)

def observations :=
  let x := prior h b p.H (monus a.columns r)
  let T := precision a r h b p.H extra
  le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
    traces a.generator a.degree h.generator h.gap T ⋏
    TerminalGeneratorFilling.filling a.filling a.rows a.coordinates h.filling ⋏
    size a.classes a.group (pw p.x (num 99)) ⋏
    side s.conjugate s.left p a a.conjugate r T h.entries x.short ⋏
    side s.original s.right p a a.original r T h.entries x.short

def allowances (h : Heights) (b : Budget) :=
  le one h.gamma ⋏ le one h.volume ⋏
  zle (ZT.ofNat zero) b.gammaArch ⋏ zle (ZT.ofNat zero) b.volumeArch

theorem lift (hp : Γ ⊢[PRAAx] le one p.H) (pos : Γ ⊢[PRAAx] allowances h b)
    (src : Γ ⊢[PRAAx] observations s p a r h b extra) :
    Γ ⊢[PRAAx] tests s p (units a) r h b extra := by
  let u := monus a.columns r
  let D := precision a r h b p.H extra
  dsimp only [observations] at src
  ipra_rcases src as ⟨hm,hb,hc,hx,hr,gen,fill,card,left,right⟩
  have close := gen.andE₂.andE₂.andE₂.andE₂.andE₂
  unfold allowances at pos
  ipra_rcases pos as ⟨hg,hv,g,v⟩
  have gam := automatic a.generator a.degree D h.gamma p.H u b.gammaArch hp hg g close
  have vol := automatic a.generator a.degree D h.volume p.H u b.volumeArch hp hv v close
  dsimp only [tests]
  exact .andI hm (.andI hb (.andI hc (.andI hx (.andI hr (.andI gen (.andI fill
    (.andI card (.andI left (.andI right (.andI gam vol))))))))))

theorem rank (src : Γ ⊢[PRAAx] tests s p a r h b extra) :
    Γ ⊢[PRAAx] regular a.generator a.degree := by
  let D := precision a r h b p.H extra
  have t : Γ ⊢[PRAAx] traces a.generator a.degree h.generator h.gap D :=
    src.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  unfold traces at t
  ipra_rcases t as ⟨len,hH,hQ,caps,sep,close⟩
  have paid : Γ ⊢[PRAAx] le (TerminalGeneratorRank.denominator a.degree h.generator h.gap) D :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  exact certified _ _ _ _ _ len hH hQ caps sep paid close

#print axioms lift
#print axioms rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
