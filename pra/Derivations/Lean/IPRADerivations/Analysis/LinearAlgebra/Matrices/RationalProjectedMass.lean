import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Compare restrictions of initially different dimensions

The zeroth projected trace fixes the dimension of the restriction.
The remaining traces are needed only through that dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq subst_matTrace)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P Q r s V W L R D E k j : PTm n}

theorem projectedTrace_zero (A P r : PTm n) :
    Γ ⊢[PRAAx] projectedTrace A P r zero ≐ matTrace P r := by
  unfold projectedTrace
  ipra_rw [power_zero] using [subst_matTrace,subst_matMul]
  exact matTrace_congr_matEq (matMul_id_left _ _ _)

theorem determinants_of_projected_traces
    (u : Γ ⊢[PRAAx] restricted A P V L D r k) (v : Γ ⊢[PRAAx] restricted B Q W R E s j)
    (mass : Γ ⊢[PRAAx] projectedTrace A P r zero ≐ projectedTrace B Q s zero)
    (tr : Γ ⊢[PRAAx] sameProjectedTraces A P r B Q s k) :
    Γ ⊢[PRAAx] k ≐ j ⋏ rationalEq (determinant D k) (determinant E j) := by
  have eq := ipra_chain [← projectedTrace_zero A P r, mass, projectedTrace_zero B Q s]
  have dim := equal_dimensions u v (rationalEq_of_eq eq)
  refine .andI dim ?_
  ipra_rw [dim.eqSymm] at v using [subst_restricted]
  ipra_rw [dim.eqSymm] using [subst_rationalEq,subst_determinant]
  exact determinant_of_projected_traces u v tr

#print axioms projectedTrace_zero
#print axioms determinants_of_projected_traces

end LeanProofs.IPRA.Analysis.RationalCyclicAction
