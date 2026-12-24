import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitOrbitPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProjectionAction
import IPRADerivations.Algebra.FiniteAlgebra.TranslationPowerReduction

/-! # The projected orbit products of a unit give its powers in the quotient -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
  (read NormCycle)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalCyclicProduct (orbitProduct_succ orbitProduct_zero)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n g v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

private theorem initial (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v) :
    (read (projectedOrbit p S v π) zero ≐ R.e) ∈ theory M x := by
  rw [projectedOrbit_at]
  have eq := d.congr (a.prefix t zero) t.identity_fixed.column (by
    ipra_derive []
    exact orbitProduct_zero _ _ _ _ _)
  exact ipra_fact [eq,u := d.identity t] => eq.eqTrans u

private theorem advance (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v) (i : PTm 1)
    (ih : (read G (read (projectedOrbit p S v π) i) ≐ R.e) ∈ theory M x) :
    (read (projectedOrbit p S v π) (succ i) ≐
      R.mul (read (projectedOrbit p S v π) i) (read π v)) ∈ theory M x := by
  rw [projectedOrbit_at] at ih
  rw [projectedOrbit_at,projectedOrbit_at]
  have b := a.prefix t i
  have eq := d.congr (a.prefix t (succ i)) (a.mul (b.action t) t.source) (by
    ipra_derive []
    exact orbitProduct_succ _ _ _ _ _ _)
  ipra_derive [eq,m := d.map a (b.action t),u := d.action_fixed b ih,
    swap := d.group.comm (d.into a) (d.into b)]
  exact ipra_chain [eq,m,congrInst3 R.op (.eqRefl _) u (.eqRefl (var 0)),swap]

theorem UnitProjection.norm_cycle (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v)
    (fix : (read G (read π v) ≐ R.e) ∈ theory M x) :
    NormCycle M x R F (projectedOrbit p S v π) (read π v) n := by
  let J := projectedOrbit p S v π
  have into (i : PTm 1) : lt (read J i) R.size ∈ theory M x := by
    unfold J
    rw [projectedOrbit_at]
    exact d.into (a.prefix t i)
  have invariant (i : PTm 1) : (read G (read J i) ≐ R.e) ∈ theory M x := by
    let y := Syn.shift (var 0 : PTm 1)
    let φ := inst2 G (inst2 J (var 0) y) y ≐ Syn.shift R.e
    refine bounded_induction (M := M) (x := x)
      (P := fun k => (read G (read J k) ≐ R.e) ∈ theory M x)
      i (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
    · intro k
      simp only [φ,y,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
        TranslationTable.read]
    · ipra_derive [e := initial d t a,u := d.difference.identity d.group]
      exact (congrInst2 G e (.eqRefl (var 0))).eqTrans u
    · intro k _ ih
      ipra_derive [ih,fix,e := advance d t a k ih,m := d.difference.map (into k) (d.into a),
        u := d.group.left d.group.identity]
      exact ipra_chain [congrInst2 G e (.eqRefl (var 0)),m,
        congrInst3 R.op ih fix (.eqRefl (var 0)),u]
  refine ⟨⟨into,initial d t a,fun i => advance d t a i (invariant i)⟩,t.positive,d.into a,?_⟩
  rw [projectedOrbit_at]
  exact ipra_fact [eq := d.orbit a] => eq.eqSymm

#print axioms UnitProjection.norm_cycle

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
