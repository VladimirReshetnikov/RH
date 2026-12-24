import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Scaling all exponents raises the orbit monomial to a power -/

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

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

theorem PeriodicAction.scale_power (t : PeriodicAction M x p S n)
    (V : PTm 2) (A : PTm 3) (q c : PTm 1) :
    matEq (orbitMonomial V (scaleBox c A) p.E p.e S p.d q n (var 0))
      (powerValue p.E p.e p.d (orbitMonomial V A p.E p.e S p.d q n (var 0)) c)
      p.d one ∈ theory M x := by
  let X := orbitMonomial V A p.E p.e S p.d q n (var 0)
  let F := orbitMonomial (scaledSeed V) (scaledTable A) (Syn.shift p.E)
    (Syn.shift p.e) (Syn.shift S) (Syn.shift p.d) (Syn.shift q) (Syn.shift n)
    (pairT (var 0) (Syn.shift (var 0 : PTm 1)))
  let G := powerValue (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d) (Syn.shift X) (var 0)
  have test : BoundedTest (matEq F G (Syn.shift p.d) one) :=
    ⟨matEqB F G (Syn.shift p.d) one,fun _ _ => Iff.rfl⟩
  refine bounded_induction (M := M) (x := x)
    (P := fun i => matEq (orbitMonomial V (scaleBox i A) p.E p.e S p.d q n (var 0))
      (powerValue p.E p.e p.d X i) p.d one ∈ theory M x) c test ?_ ?_ ?_
  · intro i
    simp only [F,G,subst_matEq,subst_orbitMonomial,subst_powerValue,subst_pairT,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,InductTactics.subst_one]
    have read := orbitMonomial_scaleBox (M := M) (x := x) p.E p.e S p.d q n V A i
    constructor
    · intro eq
      ipra_derive [eq,read]
      exact matEq_trans (matEq_symm read) eq
    · intro eq
      ipra_derive [eq,read]
      exact matEq_trans read eq
  · have base : matEq (orbitMonomial V (scaleBox zero A) p.E p.e S p.d q n (var 0))
        p.e p.d one ∈ theory M x := by
      apply t.orbitMonomial_zero
      intro i j _ _
      rw [scaleBox_at]
      ipra_derive []
      exact zero_mul _
    ipra_derive [base]
    exact matEq_trans base (matEq_symm (powerValue_zero p.E p.e p.d X))
  · intro i _ ih
    ipra_derive [ih,ord := t.source,a := t.scale_succ V A q i]
    refine matEq_trans a (matEq_trans ?_ (matEq_symm (powerValue_succ p.E p.e p.d X i)))
    ipra_alg_expr ord.andE₁.andE₁ with [ih]
    rw [ih,_root_.mul_comm]

#print axioms PeriodicAction.scale_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
