import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitPrefixCell
import IPRADerivations.Foundations.GeneratedModels.BoxPrefixParameter

/-! # Read the size of a partial product from a variable cutoff -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox packedCut packedCut_at)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q a v w : PTm 1}

theorem UnitColumn.pow_mul_congr (c : UnitColumn M x p a)
    (b : UnitColumn M x p v) (d : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (k : PTm 1)
    (eq : matEq v w p.d one ∈ theory M x) :
    (unitSize p.d p.D (powerTimes p.E p.e p.d a v k) ≐
      unitSize p.d p.D (powerTimes p.E p.e p.d a w k)) ∈ theory M x := by
  refine (c.pow_mul b ord k).size_congr (c.pow_mul d ord k) ?_
  unfold powerTimes
  ipra_derive [ord,eq]
  ipra_alg_expr ord.andE₁.andE₁ with [eq]
  rw [eq]

theorem SeedUnits.slice_size (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (c : UnitColumn M x p a) (A : PTm 3) (k N : PTm 1) :
    (unitSize p.d p.D (powerTimes p.E p.e p.d a
      (orbitMonomial (scaledSeed V) (packedCut A) p.E p.e S p.d q n (pairT (pairT q k) (var 0))) N) ≐
      unitSize p.d p.D (powerTimes p.E p.e p.d a (orbitValue p S n q V (cutBox A q k)) N))
        ∈ theory M x := by
  have seed (j : PTm 1) :
      (inst2 (scaledSeed V) j (pairT (pairT q k) (var 0)) ≐ inst2 V j (var 0)) ∈ theory M x := by
    ipra_derive []
    exact scaledSeed_at _ _ _ _
  refine c.pow_mul_congr (t.orbitMonomial_unit _ n (fun j hj =>
    (u j hj).of_code (seed j))) (t.orbitMonomial_unit _ n u) t.source N ?_
  exact orbitMonomial_congr₂ _ _ _ _ (fun j _ => seed j) (fun i j _ _ => packedCut_at A q k i j)

#print axioms UnitColumn.pow_mul_congr
#print axioms SeedUnits.slice_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
