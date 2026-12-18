import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorComparison

/-! Price a cofinal sample with the number of translates actually
selected. The greedy sample specializes this comparison to its own
translate count. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalGainScalarMeshBudget (rate)
open TerminalLatticeSample (allowance countedAllowance fixed localProducer rateReading)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (coefficient denominator exact_scale)
open TerminalRateExactFees (Arch)
open TerminalRateResidual (credit residual)
open TerminalRateSchedule (price scheduled window)
open TerminalSourceMeshPrice (check)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (x t B p I r v count d : PTm 1)

def schedule (z : Chart) :=
  let o := data s x t B p
  price s x t B p I (demand z o r (denominator s x t B)) (z.extent o)

def countedBalance (z : Chart) (a : Arch) :=
  let o := data s x t B p
  let D := denominator s x t B
  let j := rate o.far*coefficient s x t
  let c := schedule s x t B p I r z
  let target := TerminalRateResidual.allowance s x t B r v count d
  check o r D one j c.mesh c.horizon ((bill z o a D c).total z.auxiliary) target
    (credit s x t B p c.mesh c.horizon)

theorem signed_counted_cofinal (f : Data 1) (L : PTm 1) (u : TerminalLatticeSample.SignedRows) (a : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hb : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data s x t B p))
    (hm : Γ ⊢[PRAAx] le one f.degree) (hP : Γ ⊢[PRAAx] le one u.power) :
    let o := data s x t B p
    let D := denominator s x t B
    let z := (u.input f L r).chart r
    (Γ ⊢[PRAAx] countedBalance s x t B p I r f.columns count d z a) →
    (Γ ⊢[PRAAx] u.observation f L r (rates a D f.columns) o D (precision z o r D)
      (countedAllowance s x t B r f.columns d count zero zero zero)) := by
  intro o D z hpay
  let c := schedule s x t B p I r z
  let b := bill z o a D c
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ large hb).andE₁
  have src := TerminalGeneratorComparison.source_at s x t B p (u.input f L r)
    r b D sources large hb hp.andE₁
  have fund := scheduled s x t B p I (demand z o r D) (z.extent o) left right sources large hb hp
  have pay := residual s x t B p c.mesh c.horizon r f.columns count d
    (b.total z.auxiliary) right sources.andE₁ sources.andE₂ large hb hpay
  exact signed_sample f L r o u a D _ c hm hP hd src fund pay

theorem counted_cofinal (f : Data 1) (L P τ h k : PTm 1) (g w : PTm 2) (a : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hb : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data s x t B p))
    (hm : Γ ⊢[PRAAx] le one f.degree) (hP : Γ ⊢[PRAAx] le one P) :
    let o := data s x t B p
    let D := denominator s x t B
    let z := chart f L r o P τ h k g w
    (Γ ⊢[PRAAx] countedBalance s x t B p I r f.columns count d z a) →
    (Γ ⊢[PRAAx] rateReading f L r (rates a D f.columns) o P τ h k g w D (precision z o r D)
      (countedAllowance s x t B r f.columns d count zero zero zero)) :=
  signed_counted_cofinal s x t B p I r count d f L
    (sampleRows f L r (data s x t B p) P τ h k g w) a left right sources large hb hp hm hP

def balance (z : Chart) (a : Arch) :=
  countedBalance s x t B p I r v (SpreadGreedyScalar.translates s x t B v d) d z a

theorem cofinal (f : Data 1) (L P τ h k : PTm 1) (g w : PTm 2) (a : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hb : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data s x t B p))
    (hm : Γ ⊢[PRAAx] le one f.degree) (hP : Γ ⊢[PRAAx] le one P) :
    let o := data s x t B p
    let D := denominator s x t B
    let z := chart f L r o P τ h k g w
    (Γ ⊢[PRAAx] balance s x t B p I r f.columns d z a) →
    (Γ ⊢[PRAAx] rateReading f L r (rates a D f.columns) o P τ h k g w D (precision z o r D)
      (allowance s x t B r f.columns d zero zero zero)) :=
  counted_cofinal s x t B p I r (SpreadGreedyScalar.translates s x t B f.columns d) d
    f L P τ h k g w a left right sources large hb hp hm hP

#print axioms signed_counted_cofinal
#print axioms counted_cofinal
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
