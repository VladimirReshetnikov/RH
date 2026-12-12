import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorStage

/-! Pay the comparison with the actual monic solver from the trace
precision. Choose a resolution from the strict Gram margins and the
separation of the generator images. The trace demand is independent
of the recovered coefficients and the solver stage. Those later data
enter only the integer gap test and the delayed root computation.
The matching supplies the needed separation on that very grid. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalMetric (bounded)
open GaussianRationalSeparatedDeflation (separation)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarNorm (norm)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorMargin (strict sufficient)
open TerminalGeneratorProduct (demand)
open TerminalGeneratorRank (denominator)
open TerminalGeneratorSide (price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalGeneratorSchedule

def traces (A m H Q D : PTm n) :=
  length A ≐ m ⋏ le one H ⋏ le one Q ⋏ images A m H ⋏ separation A Q ⋏ close A m D

def resolution (Q p : PTm n) := succ (two*Q)+p
def charge (m H Q p : PTm n) :=
  let R := resolution Q p
  denominator m H Q + R + demand m H Q R

ipra_subst traces
ipra_subst resolution
ipra_subst charge

theorem paid (A m H Q D p : PTm n)
    (h : Γ ⊢[PRAAx] traces A m H Q D) (hd : Γ ⊢[PRAAx] le (charge m H Q p) D) :
    let R := resolution Q p
    Γ ⊢[PRAAx] TerminalGeneratorSide.generator A m H Q D R ⋏
      le (demand m H Q R) D ⋏ lt (two*Q) R ⋏ le p R := by
  unfold traces at h
  ipra_rcases h as ⟨ha,hH,hQ,b,sep,ok⟩
  have f := le_trans (le_add_right _ _) hd
  have rank := le_trans (le_add_right _ _) f
  have rad := le_trans (le_add_left _ _) f
  refine .andI ?_ (.andI (le_trans (le_add_left _ _) hd) (.andI (le_add_right _ _) (le_add_left _ _)))
  unfold TerminalGeneratorSide.generator
  ipra_split! <;> assumption

end TerminalGeneratorSchedule

namespace TerminalTraceGram.Data

open TerminalGeneratorSchedule (traces charge resolution)
variable (a : Data n)

def traceDemand (r H Q B K L₀ M₀ L M : PTm n) :=
  charge a.degree H Q (price a.degree H Q B a.classes a.rows a.coordinates K
    a.group a.support r L₀ M₀ L M)

theorem estimate_of_traces (r L M U V H Q D B K L₀ M₀ : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hc : Γ ⊢[PRAAx] le one a.classes)
    (hX : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columns r L M U V)
    (gen : Γ ⊢[PRAAx] traces a.generator a.degree H Q D)
    (hf : Γ ⊢[PRAAx] TerminalGeneratorFilling.filling a.filling a.rows a.coordinates K)
    (hL : Γ ⊢[PRAAx] strict L₀ L) (hM : Γ ⊢[PRAAx] strict M₀ M)
    (hd : Γ ⊢[PRAAx] le (a.traceDemand r H Q B K L₀ M₀ L M) D)
    (left : Γ ⊢[PRAAx] a.supplied a.conjugate r D B L₀ M₀)
    (right : Γ ⊢[PRAAx] a.supplied a.original r D B L₀ M₀) :
    Γ ⊢[PRAAx] bounded (embed (norm (a.field r).F (a.field r).D a.degree))
      (pw U a.degree) (pw V a.degree) := by
  let p := price a.degree H Q B a.classes a.rows a.coordinates K a.group a.support r L₀ M₀ L M
  let R := resolution Q p
  let E := demand a.degree H Q R
  let z := a.field r
  let J := TerminalGeneratorGap.divisor Q
  let S := z.gapDenominator U V E J
  have funded := TerminalGeneratorSchedule.paid _ _ _ _ _ p gen hd
  dsimp only at funded
  ipra_rcases funded as ⟨data,hdemand,apart,late⟩
  have margin := sufficient _ _ _ _ _ _ _ _ _ hL hM late
  have hj := TerminalGeneratorGap.positive Q gen.andE₂.andE₂.andE₁
  have grid := TerminalGeneratorSeparation.samples a.generator a.degree H Q D R S
    data hm apart hdemand (z.gap_enough U V E J)
  have each (P : PTm n) (s : Γ ⊢[PRAAx] a.supplied P r D B L₀ M₀) :
      Γ ⊢[PRAAx] TerminalThetaSamples.samples a.filling (a.packets P r) (pred a.degree)
        a.classes a.rows a.coordinates a.columns a.group a.support (z.sampleList S) a.degree r L M :=
    TerminalGeneratorSide.samples _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hb hc hX hr data grid.andE₁ hf s.andE₁ margin s.andE₂
  exact z.aggregate_of_gap r L M U V E J hm (Common.one_le_mul _ _ hb hc) hr hs hv hj grid.andE₂ pay
    (TerminalThetaSamples.gram_tests a.filling (a.packets a.conjugate r) (a.packets a.original r)
      (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support (z.sampleList S)
      a.degree r L M hb hc hr (each _ left) (each _ right))

#print axioms TerminalGeneratorSchedule.paid
#print axioms estimate_of_traces

end TerminalTraceGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
