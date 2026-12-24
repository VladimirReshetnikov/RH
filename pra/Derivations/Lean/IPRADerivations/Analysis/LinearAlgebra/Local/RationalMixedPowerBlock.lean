import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitMixedPower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerResidue

/-! # Bounding a block of paired powers after an initial power -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matEq_of_eq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w z : PTm 1}

private theorem mixed_or_zero (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (c : UnitColumn M x p z) (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (k : PTm 1) {B : PTm 1}
    (mix : (k ≐ zero) ∈ theory M x ∨ le (unitSize p.d p.D (algMul p.E p.d v w)) B ∈ theory M x) :
    le (unitSize p.d p.D (powerTimes p.E p.e p.d v (powerTimes p.E p.e p.d w z k) k))
      (pw B k * unitSize p.d p.D z) ∈ theory M x := by
  rcases mix with hk | bound
  · ipra_derive [hk,l := a.pow_mul_zero (b.pow_mul c ord zero) ord,r := b.pow_mul_zero c ord]
    ipra_rw* [hk] using [subst_le,subst_unitSize,subst_powerTimes,pw,subst_ap2]
    exact le_congr (l.eqTrans r).eqSymm
      ((congrMul (pw_zero B) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (le_refl _)
  · exact a.mixed_power b c ord bound k

theorem UnitColumn.mixed_block (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (c : UnitColumn M x p z) (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (N k : PTm 1) {B : PTm 1}
    (mix : (k ≐ zero) ∈ theory M x ∨ le (unitSize p.d p.D (algMul p.E p.d v w)) B ∈ theory M x) :
    le (unitSize p.d p.D (powerTimes p.E p.e p.d v (powerTimes p.E p.e p.d w z k) (N+k)))
      (pw B k * unitSize p.d p.D (powerTimes p.E p.e p.d v z N)) ∈ theory M x := by
  have eq := (a.pow_mul (b.pow_mul c ord k) ord (N+k)).size_congr
    (a.pow_mul (b.pow_mul (a.pow_mul c ord N) ord k) ord k) (by
      unfold powerTimes
      ipra_derive [ord]
      have h : [orderData p.E p.e p.d p.D] ⊢[PRAAx] matEq (powerValue p.E p.e p.d v (N+k))
          (algMul p.E p.d (powerValue p.E p.e p.d v N) (powerValue p.E p.e p.d v k)) p.d one :=
        matEq_of_eq (power_code_mul v N k ord.andE₁.andE₁.andE₁).eqSymm
      ipra_alg_expr ord.andE₁.andE₁ with [h]
      rw [h]
      ac_rfl)
  ipra_derive [eq,bound := mixed_or_zero a b (a.pow_mul c ord N) ord k mix]
  exact le_congr eq.eqSymm (.eqRefl _) bound

#print axioms mixed_or_zero
#print axioms UnitColumn.mixed_block

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
