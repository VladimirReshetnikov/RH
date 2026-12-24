import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Preserving equality of orbit products under a common scaling -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory scaleBox scaleBox_at)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalOrthogonalBasis (matEqB)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans subst_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q : PTm 1}

theorem PeriodicAction.scale_eq (t : PeriodicAction M x p S n)
    {V : PTm 2} {A B : PTm 3} (c : PTm 1)
    (h : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (orbitMonomial V B p.E p.e S p.d q n (var 0)) p.d one ∈ theory M x) :
    matEq (orbitMonomial V (scaleBox c A) p.E p.e S p.d q n (var 0))
      (orbitMonomial V (scaleBox c B) p.E p.e S p.d q n (var 0)) p.d one ∈ theory M x := by
  let X (D : PTm 3) (k : PTm 1) := orbitMonomial V (scaleBox k D) p.E p.e S p.d q n (var 0)
  let F (D : PTm 3) := orbitMonomial (scaledSeed V) (scaledTable D) (Syn.shift p.E)
    (Syn.shift p.e) (Syn.shift S) (Syn.shift p.d) (Syn.shift q) (Syn.shift n)
    (pairT (var 0) (Syn.shift (var 0 : PTm 1)))
  have test : BoundedTest (matEq (F A) (F B) (Syn.shift p.d) one) :=
    ⟨matEqB (F A) (F B) (Syn.shift p.d) one,fun _ _ => Iff.rfl⟩
  refine bounded_induction (M := M) (x := x)
    (P := fun i => matEq (X A i) (X B i) p.d one ∈ theory M x) c test ?_ ?_ ?_
  · intro i
    simp only [F,X,subst_matEq,subst_orbitMonomial,subst_pairT,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero,InductTactics.subst_one]
    have read := orbitMonomial_scaleBox (M := M) (x := x) p.E p.e S p.d q n V
    constructor
    · intro eq
      ipra_derive [eq,a := read A i,b := read B i]
      exact matEq_trans (matEq_symm a) (matEq_trans eq b)
    · intro eq
      ipra_derive [eq,a := read A i,b := read B i]
      exact matEq_trans a (matEq_trans eq (matEq_symm b))
  · have base (D : PTm 3) : matEq (X D zero) p.e p.d one ∈ theory M x := by
      apply t.orbitMonomial_zero
      intro i j _ _
      rw [scaleBox_at]
      ipra_derive []
      exact zero_mul _
    ipra_derive [a := base A,b := base B]
    exact matEq_trans a (matEq_symm b)
  · intro i _ ih
    unfold X at ih ⊢
    ipra_derive [ih,h,ord := t.source,a := t.scale_succ V A q i,b := t.scale_succ V B q i]
    ipra_alg_expr ord.andE₁.andE₁ with [a,b,ih,h]
    rw [a,b,ih,h]

#print axioms PeriodicAction.scale_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
