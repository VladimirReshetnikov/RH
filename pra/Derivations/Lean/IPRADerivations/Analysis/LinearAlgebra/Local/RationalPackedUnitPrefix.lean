import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitPrefixCell
import IPRADerivations.Foundations.GeneratedModels.BoxPrefixParameter

/-! # Evaluating a unit product with a packed cutoff -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox packedCut packedCut_at)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q : PTm 1}

theorem SeedUnits.packed_prefix (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (A : PTm 3) (k : PTm 1) :
    let W := orbitMonomial (scaledSeed V) (packedCut A) p.E p.e S p.d q n (pairT (pairT q k) (var 0))
    UnitColumn M x p W ∧ matEq W (orbitValue p S n q V (cutBox A q k)) p.d one ∈ theory M x := by
  have seed (j : PTm 1) :
      (inst2 (scaledSeed V) j (pairT (pairT q k) (var 0)) ≐ inst2 V j (var 0)) ∈ theory M x := by
    ipra_derive []
    exact scaledSeed_at _ _ _ _
  refine ⟨t.orbitMonomial_unit _ n (fun j hj => (u j hj).of_code (seed j)), ?_⟩
  exact orbitMonomial_congr₂ _ _ _ _ (fun j _ => seed j) (fun i j _ _ => packedCut_at A q k i j)

#print axioms SeedUnits.packed_prefix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
