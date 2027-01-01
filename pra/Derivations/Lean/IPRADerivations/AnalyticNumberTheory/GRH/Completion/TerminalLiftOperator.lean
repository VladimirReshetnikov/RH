import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSingleResponse

/-! # Matrix bounds for a single translated response

The initial vector is tested once for each allowed initial digit.
Only the matrices at the edges need growth estimates. The Gram
comparison handles their incoming vectors and the final sum. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianMatrixEnergy (squaredGain rightMap_diagonal_le)
open RationalArgmin (rationalLE)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalCoefficientColumn (filledResponse)
open TerminalGramProducer (ratio)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftResidual (norm close error)
open TerminalLiftTuple (count digit valid)
open TerminalRateCeiling (top bottom)
open TerminalTraceGram (Data)

variable {M : PRAModel} {z : M.V} (s : Family)

/-- The last projection and the accuracy of the resulting response. -/
def operatorEnd (M : PRAModel) (z : M.V)
    (d : Data 1) (A T U V i j h v t a k W J D y : PTm 1) (L B : ZT 1) :=
  let w := info d A T v
  let x := observationInput t a W J D y i j h U w
  let P := s.program
  let Z := P.singleJet.withRates rates
  let F := read s.projection i j h U w
  let c := read s.radius i j h U w
  let e := read s.precision i j h U w
  let C := filledResponse (matrix d.filling d.rows d.coordinates) V d.degree i
    d.rows d.coordinates d.support
  squaredGain F d.rows (P.width x k) (ratio (top J B) (bottom J B)) ∈ theory M z ∧
  le one e ∈ theory M z ∧
  close C (Z.restrict x k F d.rows) d.rows a zero c e ∈ theory M z ∧
  rationalLE (error d.rows c e) (Z.bound (top J L) (bottom J L) x k (top J B) (bottom J B)) ∈ theory M z

def operatorTail (M : PRAModel) (z : M.V)
    (d : Data 1) (A T U V i j h v t a k W J D y : PTm 1) (L B : ZT 1) :=
  let w := info d A T v
  let Y := packed W J D y (extraData i j h U w)
  let x := observationInput t a W J D y i j h U w
  let P := s.program
  (∀ p, lt p (count P.radix x k) ∈ theory M z → ∀ l, lt l k ∈ theory M z →
    squaredGain (P.matrix P.jet x p l) (P.width x (succ l)) (P.width x l)
      (ratio (quoteNum rates l J Y) (quoteDen rates l J Y)) ∈ theory M z) ∧
  s.operatorEnd M z d A T U V i j h v t a k W J D y L B

def operatorTest (M : PRAModel) (z : M.V) (R : PTm 2)
    (d : Data 1) (A T U V i j h v t a k W J D y : PTm 1) (L B : ZT 1) :=
  let x := observationInput t a W J D y i j h U (info d A T v)
  let P := s.program
  (∀ l, lt l (inst2 R zero v) ∈ theory M z →
    rationalLE (norm (inst2 P.source l x) (P.width x zero) zero)
      (ratio (top J L) (bottom J L)) ∈ theory M z) ∧
  s.operatorTail M z d A T U V i j h v t a k W J D y L B

theorem operator_response {R : PTm 2} (d : Data 1) (A T U V i j h v t a k W J D y : PTm 1)
    (L B : ZT 1) (gen : Generated M z) (reader : s.program.radix = labelReader R)
    (hJ : le one J ∈ theory M z) (hc : le one (count R v k) ∈ theory M z)
    (h₀ : le one (inst2 R zero v) ∈ theory M z)
    (test : s.operatorTest M z R d A T U V i j h v t a k W J D y L B) :
    s.single.responseTest d.filling U V d.degree i j h d.rows d.coordinates d.support y
      (info d A T v) k W J D (top J L) (bottom J L) (top J B) (bottom J B) t a ∈ theory M z := by
  obtain ⟨start,step,branch,he,near,cap⟩ := test
  let x := observationInput t a W J D y i j h U (info d A T v)
  let Z := s.program.singleJet.withRates rates
  refine s.single_response d A T U V i j h v t a k W J D y L B gen reader hJ hc ?_ ?_ ?_ he near cap
  · intro p _
    apply start
    change lt (digit s.program.radix x p zero) (inst2 R zero v) ∈ theory M z
    rw [reader]
    ipra_derive [h₀]
    exact lt_congr (label_indices R d A T t a W J D y i j h U v k p zero).andE₂.andE₁.eqSymm
      (.eqRefl _) (valid R v p zero h₀)
  · intro p hp l hl
    exact ipra_fact [q := step p hp l hl] =>
      rightMap_diagonal_le (s.program.value x p l) q
  · exact ipra_fact [branch] => rightMap_diagonal_le (Z.sum x k) branch

#print axioms operator_response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
