import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSubgroup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomialProduct
import IPRADerivations.Foundations.GeneratedModels.BoxSumLinearity
import IPRADerivations.Core.Chain

/-! # The subgroup of units represented by balanced exponent tables -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory box_sum_add)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}

theorem box_add (M : PRAModel) (x : M.V) (A B : PTm 3) (n q : PTm 1) :
    (boxSum (A+B) n q (var 0) ≐ boxSum A n q (var 0) + boxSum B n q (var 0)) ∈ theory M x := by
  apply box_sum_add
  intro i j _ _
  ipra_derive []
  simp only [inst3,PTm.subst_add]
  exact .eqRefl _

theorem PeriodicAction.orbitMonomial_add (t : PeriodicAction M x p S n) (V : PTm 2)
    (A B : PTm 3) (q k z : PTm 1) :
    matEq (orbitMonomial V (A+B) p.E p.e S p.d q k z)
      (algMul p.E p.d (orbitMonomial V A p.E p.e S p.d q k z)
        (orbitMonomial V B p.E p.e S p.d q k z)) p.d one ∈ theory M x := by
  apply t.orbitMonomial_mul
  intro i j _ _
  ipra_derive []
  simp only [inst3,PTm.subst_add]
  exact .eqRefl _

/-- Witnesses add for multiplication and swap for inversion. This argument
uses the action laws only, so it makes no independence assumption on V. -/
theorem PeriodicAction.balanced_subgroup (t : PeriodicAction M x p S n) (V : PTm 2) (q : PTm 1) :
    UnitSubgroup M x p (BalancedOrbit M x p S n q V) := by
  have comm := ipra_fact [ord := t.source] => ord.andE₁.andE₁
  constructor
  · refine ⟨zero,zero,?_,?_⟩
    · ipra_derive []
      exact .eqRefl _
    ipra_derive [comm]
    ipra_alg_expr comm
  · rintro v w _ _ eq ⟨A,B,ht,hp⟩
    refine ⟨A,B,ht,?_⟩
    ipra_derive [comm,eq,hp]
    ipra_alg_expr comm with [eq,hp]
    rw [← eq,hp]
  · rintro v w _ _ ⟨A,B,ht,hp⟩ ⟨C,D,hu,hr⟩
    refine ⟨A+C,B+D,?_,?_⟩
    · ipra_derive [ht,hu,ac := box_add M x A C n q,bd := box_add M x B D n q]
      exact ipra_chain [ac,congrAdd ht hu,← bd]
    ipra_derive [comm,hp,hr,ac := t.orbitMonomial_add V A C q n (var 0),
      bd := t.orbitMonomial_add V B D q n (var 0)]
    ipra_alg_expr comm with [ac,bd,hp,hr]
    rw [ac,bd,hp,hr]
    ring
  · rintro v a ⟨A,B,ht,hp⟩
    refine ⟨B,A,ipra_fact [ht] => ht.eqSymm,?_⟩
    ipra_derive [comm,hp,inv := (a.inverse t.source).2]
    ipra_alg_expr comm with [hp,inv]
    rw [hp,_root_.mul_left_comm,← _root_.mul_assoc,inv,_root_.one_mul]

#print axioms box_add
#print axioms PeriodicAction.orbitMonomial_add
#print axioms PeriodicAction.balanced_subgroup

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
