import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSharedGrid

/-! Source data and one resolution for all three norm comparisons.
The Gram side uses the same filling for the original and conjugate
coordinates. Gamma and volume can have different source bounds and
rational radii. All prices use only bounds known before recovery. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open TerminalGeneratorMargin (strict sufficient)
open TerminalGeneratorMultiplier (witness)
open TerminalGeneratorNorm (mesh)
open TerminalGeneratorSide (cover)
open TerminalGramProducer (Rates)

namespace TerminalGeneratorCaps

structure Radius where
  height : PTm 1
  num : PTm 1
  den : PTm 1

structure Prior where
  height : PTm 1
  gap : PTm 1
  entries : PTm 1
  filling : PTm 1
  selected : PTm 1
  short : PTm 1
  gamma : Radius
  volume : Radius

end TerminalGeneratorCaps

namespace TerminalTraceGram.Data

open TerminalGeneratorCaps (Prior)
variable {Γ : List (Fm PTm 1)} (a : Data 1) (r : PTm 1) (z : Rates) (b : Prior)

def gramPrice :=
  TerminalGeneratorSide.price a.degree b.height b.gap b.entries a.classes a.rows a.coordinates
    b.filling a.group a.support r b.selected b.short z.selectedCap z.shortCap

def jointPrice := a.gramPrice r z b +
  TerminalGeneratorMultiplier.price a.degree b.height b.gap b.gamma.height b.gamma.den z.gammaDen +
  TerminalGeneratorMultiplier.price a.degree b.height b.gap b.volume.height b.volume.den z.volumeDen

def referenceRows (D : PTm 1) :=
  TerminalGeneratorFilling.filling a.filling a.rows a.coordinates b.filling ⋏
  strict b.selected z.selectedCap ⋏ strict b.short z.shortCap ⋏
  a.supplied a.conjugate r D b.entries b.selected b.short ⋏
  a.supplied a.original r D b.entries b.selected b.short ⋏
  witness a.generator a.gamma a.degree D b.gamma.height b.gamma.num b.gamma.den z.gammaNum z.gammaDen ⋏
  witness a.generator a.volume a.degree D b.volume.height b.volume.num b.volume.den z.volumeNum z.volumeDen

theorem caps_of_references (D R P t : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hc : Γ ⊢[PRAAx] le one a.classes)
    (hX : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (pos : Γ ⊢[PRAAx] z.positive)
    (gen : Γ ⊢[PRAAx] TerminalGeneratorSide.generator a.generator a.degree b.height b.gap D R)
    (late : Γ ⊢[PRAAx] le (a.jointPrice r z b) R)
    (src : Γ ⊢[PRAAx] a.referenceRows r z b D)
    (cov : Γ ⊢[PRAAx] cover a.generator a.degree ((a.field r).sampleList (mesh P t)) R) :
    Γ ⊢[PRAAx] (a.field r).commonCaps r z P t := by
  let f := a.field r
  let S := mesh P t
  let Z := f.sampleList S
  unfold referenceRows at src
  ipra_rcases src as ⟨hf,hL,hM,left,right,gamma,volume⟩
  unfold jointPrice at late
  have first := le_trans (le_add_right _ _) late
  have margin := sufficient _ _ _ _ _ _ _ _ _ hL hM (le_trans (le_add_right _ _) first)
  have each (T : PTm 1) (s : Γ ⊢[PRAAx] a.supplied T r D b.entries b.selected b.short) :
      Γ ⊢[PRAAx] TerminalThetaSamples.samples a.filling (a.packets T r) (pred a.degree)
        a.classes a.rows a.coordinates a.columns a.group a.support Z a.degree r z.selectedCap z.shortCap :=
    TerminalGeneratorSide.samples _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hb hc hX hr gen cov hf s.andE₁ margin s.andE₂
  have tests := TerminalThetaSamples.gram_tests a.filling (a.packets a.conjugate r) (a.packets a.original r)
    (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support Z
    a.degree r z.selectedCap z.shortCap hb hc hr (each _ left) (each _ right)
  have gram := TerminalGramProducer.price a.columns r z.selectedNum z.selectedDen z.shortNum z.shortDen
    pos.andE₁ pos.andE₂.andE₁
  refine .andI (f.sample_caps r _ _ _ _ t S hm (Common.one_le_mul _ _ hb hc)
    hr (z.short_sign pos) (z.gram_positive _ _ pos) (TerminalGeneratorNorm.enough _ _) gram tests) ?_
  exact .andI
      (TerminalGeneratorMultiplier.samples _ _ _ _ _ _ _ _ _ _ _ _ _ t gen margin.andE₁
        pos.andE₂.andE₂.andE₁ (le_trans (le_add_left _ _) first) gamma cov)
      (TerminalGeneratorMultiplier.samples _ _ _ _ _ _ _ _ _ _ _ _ _ t gen margin.andE₁
        pos.andE₂.andE₂.andE₂ (le_trans (le_add_left _ _) late) volume cov)

#print axioms caps_of_references

end TerminalTraceGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
