import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceOrder

/-! # Isolate the remaining field condition in the ordinary trace tables -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PairedDiscriminants (TraceProgram)
open RationalImageProjector (connected field_connected)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder
open private p2 p3 p5 p7 p11 from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor
open SpreadNeighborOrdinaryConductor (conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_field :
    let A := quadratic (n := n)
    Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField A.E A.a two :=
  RationalQuadratic.field (c := num 2310) (d := num 9239) (x := one) (y := num 9)
    (z := num 21) (t := num 64) quadratic_valid

def noSplitting (a b : PTm n) :=
  let A := tables a b
  connected A.E A.a (two * phi (conductor (succ a) b))

def data (a b : PTm n) (p : TraceProgram n) :=
  let A := tables a b
  (A.install p).orderData (phi (conductor (succ a) b)) A.frame A.rows A.scale (unitColumn a b)

theorem of_connected (a b : PTm n) (p : TraceProgram n)
    (ok : Γ ⊢[PRAAx] noSplitting a b) : Γ ⊢[PRAAx] data a b p :=
  order_data p (marked_tables a b) (dimension a b) ok

theorem of_data (a b : PTm n) (p : TraceProgram n)
    (ok : Γ ⊢[PRAAx] data a b p) : Γ ⊢[PRAAx] noSplitting a b :=
  field_connected ok.andE₁

/-- Each test uses the prime of the newly adjoined factor. -/
def residueTests (a b : PTm n) :=
  (cyclotomic (num 11) (num 10) one).residues quadratic (num 11) ⋏
  (cyclotomic (num 7) (num 6) one).residues tail11 (num 7) ⋏
  (cyclotomic (num 5) (num 4) one).residues tail7 (num 5) ⋏
  (cyclotomic (num 3) (num 2) (pw (num 3) b)).residues tail5 (num 3) ⋏
  (binary a).residues (tail3 b) (num 2)

theorem field_of_residues (a b : PTm n) (inputs : Γ ⊢[PRAAx] residueTests a b) :
    Γ ⊢[PRAAx] (tables a b).field := by
  unfold residueTests at inputs
  ipra_rcases inputs as ⟨e11,e7,e5,e3,e2⟩
  have f11 : Γ ⊢[PRAAx] (tail11 : TraceOrder n).field :=
    tensor_field p11 (cyclotomic_num 10 (by decide) (le_refl one)) quadratic_valid
      rfl quadratic_field e11
  have f7 : Γ ⊢[PRAAx] (tail7 : TraceOrder n).field :=
    tensor_field p7 (cyclotomic_num 6 (by decide) (le_refl one)) tail11_valid rfl f11 e7
  have f5 : Γ ⊢[PRAAx] (tail5 : TraceOrder n).field :=
    tensor_field p5 (cyclotomic_num 4 (by decide) (le_refl one)) tail7_valid rfl f7 e5
  have f3 : Γ ⊢[PRAAx] (tail3 b).field :=
    tensor_field p3 (ternary_valid b) tail5_valid rfl f5 e3
  exact tensor_field p2 (binary_marked a).andE₁ (tail3_valid b) rfl f3 e2

theorem data_of_residues (a b : PTm n) (p : TraceProgram n)
    (inputs : Γ ⊢[PRAAx] residueTests a b) : Γ ⊢[PRAAx] data a b p := by
  have f := field_of_residues a b inputs
  unfold TraceOrder.field at f
  ipra_rw [dimension a b] at f using [RationalBlockAlgebraDeterminant.subst_isRatField]
  exact .andI f (order a b)

#print axioms field_of_residues
#print axioms data_of_residues
#print axioms quadratic_field
#print axioms of_connected
#print axioms of_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
