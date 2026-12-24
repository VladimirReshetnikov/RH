import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitOrbitPrefix
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Stable unit labels agree on all orbit products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct orbitProduct_zero orbitProduct_succ)
open RationalMatrixAlgebra (matEq_trans matEq_symm)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L v w : PTm 1} {π Z : PTm 2}

theorem UnitLabels.stable_orbit (d : UnitLabels M x p L π Z) (t : PeriodicAction M x p S n)
    (s : StableLabels M x p S π) (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (eq : (read π v ≐ read π w) ∈ theory M x) (i : PTm 1) :
    (read π (orbitProduct p.E p.e S p.d v i) ≐
      read π (orbitProduct p.E p.e S p.d w i)) ∈ theory M x := by
  rw [← projectedOrbit_at p S v π i,← projectedOrbit_at p S w π i]
  let y := Syn.shift (var 0 : PTm 1)
  let φ := inst2 (projectedOrbit p S v π) (var 0) y ≐ inst2 (projectedOrbit p S w π) (var 0) y
  refine bounded_induction (M := M) (x := x)
    (P := fun k => (read (projectedOrbit p S v π) k ≐ read (projectedOrbit p S w π) k) ∈ theory M x)
    i (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro k
    simp only [φ,y,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      TranslationTable.read]
  · simp only [projectedOrbit_at]
    apply d.congr (a.prefix t zero) (b.prefix t zero)
    ipra_derive []
    exact matEq_trans (orbitProduct_zero _ _ _ _ _) (matEq_symm (orbitProduct_zero _ _ _ _ _))
  · intro k _ ih
    simp only [projectedOrbit_at] at ih ⊢
    have u := a.prefix t k
    have z := b.prefix t k
    have left := d.congr (a.prefix t (succ k)) (a.mul (u.action t) t.source) (by
      ipra_derive []
      exact orbitProduct_succ _ _ _ _ _ _)
    have right := d.congr (b.prefix t (succ k)) (b.mul (z.action t) t.source) (by
      ipra_derive []
      exact orbitProduct_succ _ _ _ _ _ _)
    have mid := d.mul a b (u.action t) (z.action t) eq (s u z ih)
    exact ipra_fact [left,mid,right] => ipra_chain [left,mid,← right]

#print axioms UnitLabels.stable_orbit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
