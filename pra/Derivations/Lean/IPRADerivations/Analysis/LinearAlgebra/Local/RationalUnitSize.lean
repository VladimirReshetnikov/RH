import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws

/-! # Submultiplicative coefficient height on integral units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)
open RationalMatrixAlgebra (matEq)
open RationalColumnHeight (height subst_height height_congr height_pos)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w : PTm 1}

/-- Absorb the structure constant bound into the height to make it submultiplicative. -/
def unitSize {n : ℕ} (d D v : PTm n) := factor d D * height v d

ipra_subst unitSize [subst_factor,subst_height]

theorem UnitColumn.size_congr (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (eq : matEq v w p.d one ∈ theory M x) :
    (unitSize p.d p.D v ≐ unitSize p.d p.D w) ∈ theory M x := by
  ipra_derive [iv := a.integral,iw := b.integral,eq]
  exact congrMul (.eqRefl _) (height_congr iv iw eq)

theorem UnitColumn.size_pos (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    le one (unitSize p.d p.D v) ∈ theory M x := by
  ipra_derive [ord,iv := a.integral,live := (a.mul a ord).live ord]
  have h := height_product ord.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₁ iv iv
  exact OrderTactics.one_le_of_mul_left (le_trans (height_pos live) h)

theorem UnitColumn.size_mul (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    le (unitSize p.d p.D (algMul p.E p.d v w))
      (unitSize p.d p.D v * unitSize p.d p.D w) ∈ theory M x := by
  ipra_derive [ord,iv := a.integral,iw := b.integral]
  have h := height_product ord.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₁ iv iw
  unfold unitSize
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (factor p.d p.D) h)

#print axioms UnitColumn.size_congr
#print axioms UnitColumn.size_pos
#print axioms UnitColumn.size_mul

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
