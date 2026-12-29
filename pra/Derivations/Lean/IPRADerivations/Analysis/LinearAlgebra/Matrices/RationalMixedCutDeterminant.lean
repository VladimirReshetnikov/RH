import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraceCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentRestriction

/-! # Determinants of the cut restrictions

The projected traces of all powers give the dimensions and determinants
of the two restrictions. The last theorem computes the restrictions by
selecting independent columns, so no choice of bases is required. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicAction (restricted subst_restricted equal_dimensions determinant_of_projected_traces flip)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (selectedRank restricted_idempotent imageOperator)
open RationalMatrixAlgebra (matMul)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S e c P Q m N V W L R U B k r : PTm n}

theorem restricted_determinants_of_mixed
    (data : Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N)
    (u : Γ ⊢[PRAAx] restricted A (matMul e P m m m) V L U m k)
    (v : Γ ⊢[PRAAx] restricted A (matMul e Q m m m) W R B m r) :
    Γ ⊢[PRAAx] k ≐ r ⋏ rationalEq (determinant U k) (determinant B r) := by
  have dim := equal_dimensions u v (rationalEq_of_eq (mass_of_mixed data))
  refine .andI dim ?_
  ipra_rw [dim.eqSymm] at v using [subst_restricted]
  ipra_rw [dim.eqSymm] using [subst_rationalEq,subst_determinant]
  exact determinant_of_projected_traces u v (projected_traces_of_mixed k data)

theorem cut_determinants_of_mixed (data : Γ ⊢[PRAAx] cutComparison G A T S e c P Q m N) :
    let X := matMul e P m m m
    let Y := matMul e Q m m m
    let k := selectedRank G X m m
    let r := selectedRank G Y m m
    Γ ⊢[PRAAx] k ≐ r ⋏ rationalEq (determinant (imageOperator G X A m) k)
      (determinant (imageOperator G Y A m) r) := by
  ipra_obtain ⟨h,p,q,_⟩ := data
  ipra_obtain ⟨gs,gp,_⟩ := h
  have x := cutMark_image h p
  have y := cutMark_image h q
  exact restricted_determinants_of_mixed data (restricted_idempotent gs gp x.andE₁ (flip x.andE₂))
    (restricted_idempotent gs gp y.andE₁ (flip y.andE₂))

#print axioms restricted_determinants_of_mixed
#print axioms cut_determinants_of_mixed

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
