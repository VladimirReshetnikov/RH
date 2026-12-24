import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomial
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm
import IPRADerivations.Core.RectangularSums

/-! # Ratios of orbit products with equal total exponents -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}

/-- A ratio of two orbit products with the same total exponent. The tables
are terms at the generated point, with the last variable naming that point. -/
def BalancedOrbit (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1)
    (V : PTm 2) (v : PTm 1) : Prop :=
  ∃ A B : PTm 3, (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x ∧
    matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x

theorem BalancedOrbit.change_length {r : PTm 1} (h : BalancedOrbit M x p S n q V v)
    (e : (n ≐ r) ∈ theory M x) : BalancedOrbit M x p S r q V v := by
  obtain ⟨A,B,ht,hp⟩ := h
  refine ⟨A,B,?_,?_⟩
  · ipra_derive [ht,e]
    ipra_rw [e] at ht using [RectangularSums.subst_boxSum]
    exact ht
  · ipra_derive [hp,e]
    ipra_rw [e] at hp using [RationalMatrixAlgebra.subst_matEq,
      RationalStarAlgebraTraceForm.subst_algMul,subst_orbitMonomial]
    exact hp

#print axioms BalancedOrbit.change_length

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
