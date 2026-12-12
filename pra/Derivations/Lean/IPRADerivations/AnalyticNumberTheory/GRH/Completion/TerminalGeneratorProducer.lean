import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseProducer

/-! Reach the corrected determinant comparison from labelled traces
and finite local tests. A single computed root list controls the Gram,
gamma and volume terms. The corrected multiplication matrix still
needs full rank, but none of the three estimates needs an inverse
derivative or a separate root certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open TerminalGeneratorCaps (Prior)
open TerminalGeneratorNorm (mesh)
open TerminalGeneratorSchedule (traces charge resolution)
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)

namespace TerminalGeneratorProducer

structure Local where
  power : PTm 1
  basis : PTm 2
  index : ZB
  gamma : ZB
  volume : ZB

end TerminalGeneratorProducer

namespace TerminalTraceGram.Data

open TerminalGeneratorProducer (Local)
variable {Γ : List (Fm PTm 1)} (a : Data 1) (r : PTm 1) (z : Rates) (b : Prior)

def jointDemand := charge a.degree b.height b.gap (a.jointPrice r z b)

def observations (D : PTm 1) :=
  le one a.degree ⋏ le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏
  z.positive ⋏ traces a.generator a.degree b.height b.gap D ⋏
  le (a.jointDemand r z b) D ⋏ a.referenceRows r z b D

theorem norms_of_traces (D : PTm 1) (h : Γ ⊢[PRAAx] a.observations r z b D) :
    Γ ⊢[PRAAx] (a.field r).norms r z := by
  let f := a.field r
  let p := a.jointPrice r z b
  let R := resolution b.gap p
  let E := TerminalGeneratorProduct.demand a.degree b.height b.gap R
  let J := TerminalGeneratorGap.divisor b.gap
  let P := f.commonBudget r z E J
  let t := f.commonClock r z
  unfold observations at h
  ipra_rcases h as ⟨hm,hb,hc,hX,hr,pos,gen,hd,src⟩
  have prices := TerminalGeneratorSchedule.paid _ _ _ _ _ p gen hd
  dsimp only at prices
  ipra_rcases prices as ⟨data,hdemand,apart,late⟩
  have hj := TerminalGeneratorGap.positive b.gap gen.andE₂.andE₂.andE₁
  have allocation := f.scheduled (Γ := Γ) r z E J
  have grid := TerminalGeneratorSeparation.samples a.generator a.degree b.height b.gap D R
    (mesh P t) data hm apart hdemand allocation.andE₁
  exact f.norms_of_grid r z J P t hm pos hj grid.andE₂ allocation.andE₂
    (a.caps_of_references r z b D R P t hm hb hc hX hr pos data late src grid.andE₁)

def producer (c : Local) : TerminalCorrectedProducer.Input :=
  ⟨a.field r,c.power,c.basis,c.index,c.gamma,c.volume⟩

theorem sizes_from_traces (D : PTm 1) (c : Local) (s : SourceData) (B : Budget) (L : PTm 1)
    (h : Γ ⊢[PRAAx] a.observations r z b D)
    (hL : Γ ⊢[PRAAx] le one L)
    (rank : Γ ⊢[PRAAx] (a.field r).full r)
    (pay : Γ ⊢[PRAAx] (a.producer r c).affordable r B L z)
    (places : Γ ⊢[PRAAx] (a.producer r c).localTests r s) :
    Γ ⊢[PRAAx] ((a.producer r c).data r s B L).sizes r := by
  let u := a.producer r c
  have n := a.norms_of_traces r z b D h
  have hm := h.andE₁
  have pos := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact u.separate r s B L _ (z.gramNum a.columns r) (z.gramDen a.columns r)
    z.gammaNum z.gammaDen z.volumeNum z.volumeDen hm hL
    ((a.field r).inverse_of_rank r hm rank)
    (z.gram_positive _ _ pos) pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂
    n.andE₁ n.andE₂.andE₁ n.andE₂.andE₂ pay (u.finite_of_tests r s places)

#print axioms norms_of_traces
#print axioms sizes_from_traces

end TerminalTraceGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
