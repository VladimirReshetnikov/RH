import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMomentPrice

/-! Pay the twelfth-power second moment by termwise scalar tests on the signed error of the unfolded table. The stronger uniform premise is optional. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (diagonal diagonal_at cyclic)
open SpreadMatrixCompression (energy rowGram)
open SpreadProjectedOrbit (sixth unscaled)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

def rectangle (Z M N a : PTm n) (Ω : Set (Fm PTm n)) :=
  ∀ i j : PTm n, lt i M ∈ Ω → lt j N ∈ Ω → small a (cell Z i j) ∈ Ω

theorem rectangle_cost (Z M N a : PTm n) (max : Maximal Consistent Ω)
    (e : rectangle Z M N a Ω) :
    positive (qsub (qmul (naturalPoint M) (qmul (naturalPoint N) a)) (energy Z M N)) ∈ Ω := by
  refine reprice max (cyclic (adjoint Z M N) Z N M)
    (uniform_mem diagonal M (rowGram Z M N) _ max ?_)
  intro i hi
  rw [diagonal_at]
  exact row_cost _ _ _ _ _ max hi (fun j hj => e i j hi hj)

theorem weighted_cost (Z M N k w : PTm n) (max : Maximal Consistent Ω)
    (e : rectangle Z M N (allowance (k*(M*N)) w) Ω) :
    positive (qsub (naturalPoint w) (qmul (naturalPoint k) (energy Z M N))) ∈ Ω := by
  let a := allowance (k*(M*N)) w
  let u := qmul (naturalPoint M) (qmul (naturalPoint N) a)
  have c := rectangle_cost Z M N a max e
  have ok : Uses Ω [positive (qsub u (energy Z M N))] := by simp [Uses,u,c]
  exact charge max (close max (Γ := []) (by simp [Uses]) (rectangle_price k M N w))
    (close max ok (weighted k u _ Prf.hyp0))

def momentEntries (E J H d b : PTm n) (Ω : Set (Fm PTm n)) :=
  rectangle E (J+H) (d*d) (allowance ((sixth b*sixth b)*((J+H)*(d*d))) (J*d)) Ω

theorem moment_estimate (E J H d b : PTm n) (max : Maximal Consistent Ω)
    (e : momentEntries E J H d b Ω) :
    unscaled E J H d b ∈ Ω :=
  weighted_cost E (J+H) (d*d) (sixth b*sixth b) (J*d) max e

#print axioms rectangle_cost
#print axioms weighted_cost
#print axioms moment_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
