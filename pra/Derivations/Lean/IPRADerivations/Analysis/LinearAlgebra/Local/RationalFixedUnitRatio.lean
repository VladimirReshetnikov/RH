import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProjection

/-! # The ratio of two fixed units with equal projection -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (respects_at)
open RationalMatrixAlgebra (matMul matEq matEq_trans matMul_congr_left matMul_congr_right)
open RationalSelectedTests (algMul_left_comm)
open RationalStarAlgebraTraceForm (algMul regRep regRep_congr_matEq algCoords_regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n v w : PTm 1}
variable {R : TranslationTable} {F G π Z : PTm 2}

theorem FixedUnit.mul (a : FixedUnit M x p S v) (b : FixedUnit M x p S w)
    (t : PeriodicAction M x p S n) : FixedUnit M x p S (algMul p.E p.d v w) := by
  have c := a.column.mul b.column t.source
  refine ⟨c.integral,c.unit,?_⟩
  ipra_derive [ord := t.source,act := t.action,fv := a.fixed,fw := b.fixed]
  exact ipra_chain matEq_trans [
    respects_at ord.andE₁.andE₁ act v w,
    matMul_congr_left (matMul S w p.d p.d one) p.d p.d one (regRep_congr_matEq (E := p.E) fv),
    matMul_congr_right (regRep p.E p.d v) p.d p.d one fw]

def unitRatio (p : OrderProgram) (v w : PTm 1) :=
  algMul p.E p.d w (unitInverse p.E p.e p.d v)

theorem UnitProjection.ratio (d : UnitProjection M x p S n R F G π Z)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v) (b : FixedUnit M x p S w)
    (eq : (read π v ≐ read π w) ∈ theory M x) :
    FixedUnit M x p S (unitRatio p v w) ∧ (read π (unitRatio p v w) ≐ R.e) ∈ theory M x ∧
      matEq (algMul p.E p.d v (unitRatio p v w)) w p.d one ∈ theory M x := by
  have r : FixedUnit M x p S (unitRatio p v w) := b.mul (a.inverse t) t
  have link : matEq (algMul p.E p.d v (unitRatio p v w)) w p.d one ∈ theory M x := by
    ipra_derive [ord := t.source,inv := (a.column.inverse t.source).2]
    exact ipra_chain matEq_trans [
      algMul_left_comm ord.andE₁.andE₁ v w (unitInverse p.E p.e p.d v),
      matMul_congr_right (regRep p.E p.d w) p.d p.d one inv,
      algCoords_regRep p.E p.e p.d w ord.andE₁.andE₁.andE₁]
  have hv := d.into a.column
  refine ⟨r,d.group.cancel_left (d.into r.column) d.group.identity hv ?_,link⟩
  have prod := d.congr (a.column.mul r.column t.source) b.column link
  ipra_derive [m := d.map a.column r.column,prod,eq,u := d.group.right hv]
  exact m.eqSymm.eqTrans (prod.eqTrans (eq.eqSymm.eqTrans u.eqSymm))

#print axioms FixedUnit.mul
#print axioms UnitProjection.ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
