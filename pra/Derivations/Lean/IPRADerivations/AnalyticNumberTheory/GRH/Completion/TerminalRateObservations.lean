import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProducer

/-! The input bounds use the four original exponents. Generate
the strict target margins and the common trace precision using
only dimensions, the chosen rank, the budget and prior heights. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateObservations

open_ipra
open TerminalGeneratorCaps (Prior Radius)
open TerminalGeneratorMultiplier (caps witness)
open TerminalGeneratorProjection (source)
open TerminalGeneratorSchedule (traces)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (scale scale_positive raw rates)
open TerminalRateCeiling (top bottom paid)
open TerminalRateMargin (cap gap strict_cap raised)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

structure Heights where
  generator : PTm 1
  gap : PTm 1
  entries : PTm 1
  filling : PTm 1
  gamma : PTm 1
  volume : PTm 1

def radius (D H : PTm 1) (a : ZT 1) : Radius := ⟨H,top D a,bottom D a⟩

def prior (h : Heights) (b : Budget) (D u : PTm 1) : Prior :=
  let s := scale D u
  ⟨h.generator,h.gap,h.entries,h.filling,
    cap s (raw u b.covolume),cap s (raw u b.short),
    radius s h.gamma (raw u b.gammaArch),radius s h.volume (raw u b.volumeArch)⟩

def precision (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra : PTm 1) :=
  let u := monus a.columns r
  a.jointDemand r (rates b D u) (prior h b D u)+extra

def multiplier (A P m T : PTm 1) (v : Radius) :=
  source A m T v.height P ⋏ caps P m v.num v.den

theorem multiplier_bound (A P m T D H : PTm 1) (a : ZT 1)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] multiplier A P m T (radius D H a)) :
    Γ ⊢[PRAAx] witness A P m T H (top D a) (bottom D a)
      (top D (raised a)) (bottom D (raised a)) :=
  .andI h.andE₁ (.andI h.andE₂ (.andI (paid D a hD).andE₁.andE₂ (gap D a hD)))

def readings (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra : PTm 1) :=
  let x := prior h b D (monus a.columns r)
  let T := precision a r h b D extra
  le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
    traces a.generator a.degree h.generator h.gap T ⋏
    TerminalGeneratorFilling.filling a.filling a.rows a.coordinates h.filling ⋏
    a.supplied a.conjugate r T h.entries x.selected x.short ⋏
    a.supplied a.original r T h.entries x.selected x.short ⋏
    multiplier a.generator a.gamma a.degree T x.gamma ⋏
    multiplier a.generator a.volume a.degree T x.volume

theorem observations (a : Data 1) (r : PTm 1) (h : Heights) (b : Budget) (D extra : PTm 1)
    (hD : Γ ⊢[PRAAx] le one D) (src : Γ ⊢[PRAAx] readings a r h b D extra) :
    let u := monus a.columns r
    Γ ⊢[PRAAx] a.observations r (rates b D u) (prior h b D u) (precision a r h b D extra) := by
  intro u
  let s := scale D u
  let T := precision a r h b D extra
  dsimp only [readings] at src
  ipra_rcases src as ⟨hm,hr,hc,hx,hk,gen,fill,left,right,g,v⟩
  have pos := scale_positive D u hD
  have gamma := multiplier_bound a.generator a.gamma a.degree T s h.gamma (raw u b.gammaArch) pos g
  have volume := multiplier_bound a.generator a.volume a.degree T s h.volume (raw u b.volumeArch) pos v
  have sel := strict_cap s (raw u b.covolume) pos
  have aux := strict_cap s (raw u b.short) pos
  have rows : Γ ⊢[PRAAx] a.referenceRows r (rates b D u) (prior h b D u) T :=
    .andI fill (.andI sel (.andI aux (.andI left (.andI right (.andI gamma volume)))))
  exact .andI hm (.andI hr (.andI hc (.andI hx (.andI hk (.andI
    (TerminalRateBudget.positive b D u hD) (.andI gen (.andI (le_add_right _ extra) rows)))))))

#print axioms multiplier_bound
#print axioms observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateObservations
