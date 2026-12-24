import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSizeProduct

/-! # Propagation of growth under one unit with small mixed products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul subst_algMul)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w y z T : PTm 1}

/-- Either v expands the unit z by T, or another unit does so and its
product with v has size strictly less than T. -/
def UnitExpansion (M : PRAModel) (x : M.V) (p : OrderProgram) (v T : PTm 1) : Prop :=
  ∀ {z}, UnitColumn M x p z →
    le (T * unitSize p.d p.D z) (unitSize p.d p.D (algMul p.E p.d v z)) ∈ theory M x ∨
      ∃ w, UnitColumn M x p w ∧
        le (T * unitSize p.d p.D z) (unitSize p.d p.D (algMul p.E p.d w z)) ∈ theory M x ∧
        lt (unitSize p.d p.D (algMul p.E p.d w v)) T ∈ theory M x

/-- If multiplication by v has not decreased size, the second alternative
at the new point would contradict submultiplicativity. -/
theorem UnitExpansion.step (h : UnitExpansion M x p v T)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v)
    (b : UnitColumn M x p z) (c : UnitColumn M x p y)
    (prod : matEq (algMul p.E p.d v z) y p.d one ∈ theory M x)
    (up : le (unitSize p.d p.D z) (unitSize p.d p.D y) ∈ theory M x) :
    le (T * unitSize p.d p.D y) (unitSize p.d p.D (algMul p.E p.d v y)) ∈ theory M x := by
  rcases h c with ok | ⟨w,d,large,small⟩
  · exact ok
  have eq := (d.mul c ord).size_congr (d.mul (a.mul b ord) ord) (by
    ipra_derive [ord,prod]
    ipra_alg_expr ord.andE₁.andE₁ with [prod]
    rw [prod])
  ipra_derive [up,eq,large,small,limit := d.size_triple a b ord,pos := b.size_pos ord]
  have lo := le_trans (mul_le_mul_left T up) (le_congr (.eqRefl _) eq large)
  exact le_lt_absurd _ (le_trans lo limit) (Order.mul_lt_mul_right pos small)

#print axioms UnitExpansion.step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
