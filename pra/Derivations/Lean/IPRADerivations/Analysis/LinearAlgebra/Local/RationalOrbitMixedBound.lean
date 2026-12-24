import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitSlice

/-! # A bounded formula comparing a partial product with powers of a chosen cell -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox cutBox_weight_zero)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {A : PTm 3}
variable {S n q a B k : PTm 1}

/-- Bound the product of a column v and k copies of a at cost B per copy. -/
def mixedBound {n : ℕ} (E e d D a B v k : PTm n) :=
  le (unitSize d D (powerTimes E e d a v k)) (pw B k * unitSize d D e)

ipra_subst mixedBound [subst_unitSize,subst_powerTimes,pw,subst_ap2]

theorem mixedBound_iff {v w r : PTm 1}
    (eq : (unitSize p.d p.D (powerTimes p.E p.e p.d a v k) ≐
      unitSize p.d p.D (powerTimes p.E p.e p.d a w k)) ∈ theory M x)
    (len : (k ≐ r) ∈ theory M x) :
    mixedBound p.E p.e p.d p.D a B v k ∈ theory M x ↔
    mixedBound p.E p.e p.d p.D a B w r ∈ theory M x := by
  constructor
  · intro h
    ipra_derive [eq,len,h]
    ipra_rw [← len] using [subst_mixedBound]
    exact le_congr eq (.eqRefl _) h
  · intro h
    ipra_derive [eq,len,h]
    ipra_rw [← len] at h using [subst_mixedBound]
    exact le_congr eq.eqSymm (.eqRefl _) h

theorem SeedUnits.mixed_zero (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (c : UnitColumn M x p a) (A : PTm 3) (B : PTm 1) :
    mixedBound p.E p.e p.d p.D a B (orbitValue p S n q V (cutBox A q zero))
      (boxSum (cutBox A q zero) n q (var 0)) ∈ theory M x := by
  have value := (t.orbitMonomial_unit (cutBox A q zero) n u).size_congr
    (UnitColumn.identity t.source) (t.cut_value_zero V A q)
  ipra_derive [value,w := cutBox_weight_zero (M := M) (x := x) A n q,
    z := c.pow_mul_zero (t.orbitMonomial_unit (cutBox A q zero) n u) t.source]
  ipra_rw [w] using [subst_mixedBound]
  exact le_congr (z.eqTrans value).eqSymm
    ((congrMul (pw_zero B) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (le_refl _)

#print axioms mixedBound_iff
#print axioms SeedUnits.mixed_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
