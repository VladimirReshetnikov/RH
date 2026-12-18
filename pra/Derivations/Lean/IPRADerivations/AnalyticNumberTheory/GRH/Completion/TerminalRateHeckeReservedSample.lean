import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFactored
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePadding

/-! # Recover the original sample after reserving comparison charges

The reserve is used only to choose a price. The field, determinant,
observation precision, and all the signed readings stay fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open SignedPrimeHeight (Correction chainTests)
open SignedPrimePadding (reserve_fees)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalCorrectedHeight (Price)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (countedAllowance rateReading)
open TerminalLocalHeight (Chart Budget)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateAccount (bill chart countedBalance demand precision rates schedule)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateExactFees (Arch fee)
open TerminalRateResidual (residual)
open TerminalRateSchedule (funded scheduled window)
open TerminalSourceMeshPrice (check)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

theorem reserved_chains (z : Chart) (W : ZB) {X Y : SignedPrimeHeight.Chain} {d : Correction}
    {R b : ZB} {v m N : PTm 1}
    (h : Γ ⊢[PRAAx] chainTests X Y d (volumeRow z) R b v m z.clearing N) :
    Γ ⊢[PRAAx] chainTests X Y d (volumeRow (reserveChart z W)) R b v m z.clearing N := by
  unfold chainTests
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨left,right,same,read,scalar,costs⟩
  exact .andI left (.andI right (.andI same (.andI
    (zle_congr (ZT.toZ_eq (reserve_fees z.volume W one z.degree _ _)).symm rfl read)
    (.andI scalar costs))))

private theorem add_fee (x y : ZT 1) {u v : ZT 1} (h : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] ZT.eq (x+(y+u)) (x+(y+v)) := by
  ipra_lc ZT.toZ_eq h

private theorem fee_same (z : Chart) (W : ZB) (o : SourceData) (D M L : PTm 1) (R : ZB) :
    fee (reserveChart z W) o D M L R = fee z o D M L R := rfl

theorem reserved_bill (z : Chart) (W : ZB) (o : SourceData) (a : Arch) (D : PTm 1) (c : Price)
    (hc : Γ ⊢[PRAAx] le one z.clearing) :
    Γ ⊢[PRAAx] ZT.eq ((bill (reserveChart z W) o a D c).total z.auxiliary)
      ((bill z o a D c).total z.auxiliary) := by
  have eq := reserved_fee z W o D c.mesh c.horizon hc
  dsimp only at eq
  simp only [fee_same] at eq
  dsimp only [bill,TerminalRateBudget.padded,TerminalRateExactFees.budget,Budget.total]
  simp only [fee_same]
  exact add_fee _ _ eq

private theorem check_congr {o : SourceData} {r D S J M L : PTm 1} {v v' b g : ZT 1}
    (eq : Γ ⊢[PRAAx] ZT.eq v v')
    (h : Γ ⊢[PRAAx] check o r D S J M L v b g) :
    Γ ⊢[PRAAx] check o r D S J M L v' b g := by
  unfold check TerminalGainPrice.target at h ⊢
  refine zle_congr ?_ rfl h
  simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_eq eq]

theorem funded_original (z : Chart) (W : ZB) {o : SourceData} {r D : PTm 1} {c : Price}
    (h : Γ ⊢[PRAAx] funded o (demand (reserveChart z W) o r D) (z.extent o) c) :
    Γ ⊢[PRAAx] funded o (demand z o r D) (z.extent o) c :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI (le_trans (reserved_demand z W o r D)
    h.andE₂.andE₂.andE₁) h.andE₂.andE₂.andE₂))

theorem signed_reserved_cofinal (s : Inputs) (x t B p I r count d : PTm 1)
    (f : Data 1) (L : PTm 1) (u : TerminalLatticeSample.SignedRows) (a : Arch) (W : ZB)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hb : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data s x t B p))
    (hm : Γ ⊢[PRAAx] le one f.degree) (hP : Γ ⊢[PRAAx] le one u.power) :
    let o := data s x t B p
    let D := denominator s x t B
    let z := (u.input f L r).chart r
    (Γ ⊢[PRAAx] countedBalance s x t B p I r f.columns count d (reserveChart z W) a) →
    (Γ ⊢[PRAAx] u.observation f L r (rates a D f.columns) o D (precision z o r D)
      (countedAllowance s x t B r f.columns d count zero zero zero)) := by
  intro o D z hpay
  let y := reserveChart z W
  let c := schedule s x t B p I r y
  let b := bill z o a D c
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ large hb).andE₁
  have src := TerminalGeneratorComparison.source_at s x t B p (u.input f L r)
    r b D sources large hb hp.andE₁
  have fund := scheduled s x t B p I (demand y o r D) (z.extent o) left right sources large hb hp
  have eq := reserved_bill z W o a D c (Common.one_le_mul _ _ hm hP)
  have pay := residual s x t B p c.mesh c.horizon r f.columns count d
    ((bill y o a D c).total z.auxiliary) right sources.andE₁ sources.andE₂ large hb hpay
  exact TerminalRateAccount.signed_sample f L r o u a D _ c hm hP hd src (funded_original z W fund) (check_congr eq pay)

theorem reserved_cofinal (s : Inputs) (x t B p I r count d : PTm 1)
    (f : Data 1) (L P τ h k : PTm 1) (g w : PTm 2) (a : Arch) (W : ZB)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hb : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] window (data s x t B p))
    (hm : Γ ⊢[PRAAx] le one f.degree) (hP : Γ ⊢[PRAAx] le one P) :
    let o := data s x t B p
    let D := denominator s x t B
    let z := chart f L r o P τ h k g w
    (Γ ⊢[PRAAx] countedBalance s x t B p I r f.columns count d (reserveChart z W) a) →
    (Γ ⊢[PRAAx] rateReading f L r (rates a D f.columns) o P τ h k g w D (precision z o r D)
      (countedAllowance s x t B r f.columns d count zero zero zero)) :=
  signed_reserved_cofinal s x t B p I r count d f L
    (TerminalRateAccount.sampleRows f L r (data s x t B p) P τ h k g w) a W
    left right sources large hb hp hm hP

#print axioms signed_reserved_cofinal
#print axioms reserved_chains
#print axioms reserved_bill
#print axioms reserved_cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
