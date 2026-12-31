import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProductLevel

/-! # The two local products form an auxiliary point

The group multiplies matrices at the width of the principal slots.
The point program reads the product at the auxiliary rank. The
dimension equality identifies these two multiplication programs. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (isometry_mul subst_isometry twoPrimeRows)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matMul subst_matMul)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (trace_basis_at_level)
open PrincipalSlots (matrix dimension groupSize productRow second)

variable {M : PRAModel} {z : M.V} {x i k A B : PTm 1}

theorem dominatesAt.product_matrix (hi : dominatesAt M z x)
    (f : matrix x A ∈ theory M z) (g : matrix x B ∈ theory M z) :
    matrix x (matMul A B (dimension x) (dimension x) (dimension x)) ∈ theory M z := by
  have dim := hi.principal_parameters.2.2
  dsimp only [matrix,dimension] at f g ⊢
  ipra_derive [dim,f,g]
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  ipra_rw [← dim] using [subst_isometry,subst_matMul]
  exact isometry_mul (tr.andE₂.andE₁.andE₁.andE₁.weaken (List.nil_subset _)) f g

theorem dominatesAt.product_point (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    auxiliaryPoint twoPrimeRows x (inst1 second x) (productRow x i k) ∈ theory M z := by
  obtain ⟨a,b⟩ := hi.assigned_matrices hi.slot_families g
  obtain ⟨u,v⟩ := hi.assigned_matrices hi.slot_families h
  exact hi.principal_point (hi.product_matrix a u) (hi.product_matrix b v)

#print axioms dominatesAt.product_matrix
#print axioms dominatesAt.product_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
