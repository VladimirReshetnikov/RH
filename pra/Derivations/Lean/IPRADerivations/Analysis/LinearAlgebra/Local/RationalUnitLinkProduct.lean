import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices

/-! # Multiplying a unit link by a column with trivial orbit product -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalCyclicProduct (orbitProduct_mul)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n η θ w v : PTm 1}

theorem UnitLink.mul (l : UnitLink M x p S n η θ w) (t : PeriodicAction M x p S n)
    (a : UnitLink M x p S n p.e p.e v) : UnitLink M x p S n η θ (algMul p.E p.d w v) := by
  refine ⟨?_,?_,?_⟩
  · ipra_derive [ord := t.source,iw := l.integral,iv := a.integral]
    exact integer_product ord.andE₂.andE₁ iw iv
  · ipra_derive [ord := t.source,lw := l.live,lv := a.live]
    exact product_live ord.andE₁ lw lv
  · ipra_derive [ord := t.source,act := t.action,link := l.link,unit := a.link]
    have c := ord.andE₁.andE₁
    have prod := orbitProduct_mul n w v c act
    ipra_alg_expr c with [prod,link,unit]
    rw [_root_.one_mul] at unit
    rw [← prod,unit,_root_.mul_one,link]

#print axioms UnitLink.mul

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
