import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelIndices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSingleRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTranslatedTests

/-! # One jet matrix per edge in a translated observation

The original tuple list supplies the count at every address. The
two signed allowances give positive denominators. Only the initial
bound, growth of the actual jet on the incoming vector, branching
and a final approximation of the filled response are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalCoefficientColumn (filledResponse)
open TerminalGramProducer (ratio)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftResidual (norm close error)
open TerminalLiftTuple (count)
open TerminalRateCeiling (top bottom paid)
open TerminalTraceGram (Data)

variable {M : PRAModel} {z : M.V} (s : Family)

def single : Family := {s with program := s.program.singleJet}

theorem single_response {R : PTm 2} (d : Data 1) (A T U V i j h v t a k W J D y : PTm 1)
    (L B : ZT 1) (gen : Generated M z) (reader : s.program.radix = labelReader R)
    (hJ : le one J ∈ theory M z) (hc : le one (count R v k) ∈ theory M z) :
    let w := info d A T v
    let Y := packed W J D y (extraData i j h U w)
    let x := observationInput t a W J D y i j h U w
    let P := s.program
    let Z := P.singleJet.withRates rates
    let F := read s.projection i j h U w
    let c := read s.radius i j h U w
    let e := read s.precision i j h U w
    let C := filledResponse (matrix d.filling d.rows d.coordinates) V d.degree i
      d.rows d.coordinates d.support
    (∀ p, lt p (count P.radix x k) ∈ theory M z →
      rationalLE (norm (P.start x p) (P.width x zero) zero) (ratio (top J L) (bottom J L)) ∈ theory M z) →
    (∀ p, lt p (count P.radix x k) ∈ theory M z → ∀ l, lt l k ∈ theory M z →
      rationalLE (norm (P.applyAt P.jet x p l (P.value x p l)) (P.width x (succ l)) zero)
        (multiply (ratio (quoteNum rates l J Y) (quoteDen rates l J Y))
          (norm (P.value x p l) (P.width x l) zero)) ∈ theory M z) →
    Z.branching x k F d.rows (top J B) (bottom J B) ∈ theory M z →
    le one e ∈ theory M z →
    close C (Z.restrict x k F d.rows) d.rows a zero c e ∈ theory M z →
    rationalLE (error d.rows c e) (Z.bound (top J L) (bottom J L) x k (top J B) (bottom J B)) ∈ theory M z →
    s.single.responseTest d.filling U V d.degree i j h d.rows d.coordinates d.support y w k W J D
      (top J L) (bottom J L) (top J B) (bottom J B) t a ∈ theory M z := by
  intro w Y x P Z F c e C start step branch he near cap
  have pos : le one (count s.program.radix x k) ∈ theory M z := by
    rw [reader]
    ipra_derive [hc]
    exact le_congr (.eqRefl _) (label_indices R d A T t a W J D y i j h U v k zero zero).andE₁.eqSymm hc
  have den (b : ZT 1) := ipra_fact [hJ] => (paid J b hJ).andE₁.andE₂
  have allSteps := P.quoted_single_all_tuples rates (pairT t a) Y gen (den L) hJ pos start step
  unfold responseTest TerminalLiftKernel.Program.test
  simp only [mem_and_iff]
  exact ⟨allSteps,den B,he,branch,near,cap⟩

#print axioms single_response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
