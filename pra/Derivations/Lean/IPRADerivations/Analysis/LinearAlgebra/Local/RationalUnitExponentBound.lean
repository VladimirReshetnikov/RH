import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitGrowth
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerUndo
import IPRADerivations.Core.PowerGap

/-! # An exponent bound from contrasting height estimates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {a v w z B C T m N : PTm 1}

/-- Compare the growth of a^N with the size of a^N z. The equation
v z = w^m lets us clear z by paying for v and m inverse factors. -/
theorem UnitExpansion.exponent_le (h : UnitExpansion M x p a T)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (u : UnitColumn M x p a)
    (v₁ : UnitColumn M x p v) (w₁ : UnitColumn M x p w) (z₁ : UnitColumn M x p z)
    (first : le (T * unitSize p.d p.D p.e) (unitSize p.d p.D a) ∈ theory M x)
    (b : le one B ∈ theory M x) (gap : le (two * B * C) T ∈ theory M x)
    (cap : le (unitSize p.d p.D (unitInverse p.E p.e p.d w)) C ∈ theory M x)
    (mn : le m N ∈ theory M x)
    (link : matEq (algMul p.E p.d v z) (powerValue p.E p.e p.d w m) p.d one ∈ theory M x)
    (mix : le (unitSize p.d p.D (powerTimes p.E p.e p.d a z N))
      (pw B N * unitSize p.d p.D p.e) ∈ theory M x) :
    le N (unitSize p.d p.D v) ∈ theory M x := by
  have c := ipra_fact [cap,pos := (w₁.inverse ord).1.size_pos ord] => le_trans pos cap
  have t := ipra_fact [b,c,gap] => le_trans (Common.one_le_mul _ _ (Common.one_le_two_mul _ b) c) gap
  have pow := u.power ord N
  have pair := u.pow_mul z₁ ord N
  have eq := (w₁.pow_mul pow ord m).size_congr (v₁.mul pair ord) (by
    unfold powerTimes
    ipra_derive [ord,link]
    ipra_alg_expr ord.andE₁.andE₁ with [link]
    rw [← link]
    ac_rfl)
  ipra_derive [b,c,gap,mn,mix,eq,pos := (UnitColumn.identity ord).size_pos ord,
    low := h.power_lower ord u t first N,undo := w₁.undo_power pow ord cap m,
    hi := v₁.size_mul pair ord]
  apply PowerGap.exponent_le b c pos gap mn
  have total := le_trans (le_congr eq.eqSymm (.eqRefl _) hi) (mul_le_mul_left _ mix)
  exact le_trans low (le_trans undo (mul_le_mul_left _ total))

#print axioms UnitExpansion.exponent_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
