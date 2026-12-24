import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitHeightDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerValue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws

/-! # Height descent from one small product with a power of a seed -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cellBox)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)
open RationalColumnHeight (height height_congr)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q L : PTm 1} {V : PTm 2}

/-- If u b = a, first estimate the height of a v and pay for the inverse of b once. -/
theorem UnitColumn.quotient_height {u a b v : PTm 1}
    (hu : UnitColumn M x p u) (ha : UnitColumn M x p a) (hb : UnitColumn M x p b)
    (hv : UnitColumn M x p v) (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (link : matEq (algMul p.E p.d u b) a p.d one ∈ theory M x) :
    le (height (algMul p.E p.d u v) p.d)
      (factor p.d p.D * height (unitInverse p.E p.e p.d b) p.d *
        height (algMul p.E p.d a v) p.d) ∈ theory M x := by
  obtain ⟨bi,inv⟩ := hb.inverse ord
  have av := ha.mul hv ord
  ipra_derive [ord,link,inv,x₁ := (hu.mul hv ord).integral,x₂ := (av.mul bi ord).integral,
    av₁ := av.integral,bi₁ := bi.integral]
  have bnd := height_product ord.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₁ av₁ bi₁
  refine le_congr (height_congr x₂ x₁ ?_) (.eqRefl _) bnd
  ipra_alg_expr ord.andE₁.andE₁ with [link,inv]
  rw [← link,_root_.mul_right_comm]
  congr 1
  rw [_root_.mul_assoc,inv,_root_.mul_one]

theorem SeedUnits.peak_shortening (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (drop : ∀ {v}, UnitColumn M x p v → lt L (height v p.d) ∈ theory M x →
      ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      lt (factor p.d p.D * height (unitInverse p.E p.e p.d
        (orbitMonomial V one p.E p.e S p.d q n (var 0))) p.d *
        height (algMul p.E p.d (powerValue p.E p.e p.d
          (orbitMonomial V (cellBox i j) p.E p.e S p.d q n (var 0)) (n * q)) v) p.d)
        (height v p.d) ∈ theory M x) :
    UnitShortening M x p (BalancedOrbit M x p S n q V) L := by
  intro v a large
  obtain ⟨i,j,hi,hj,small⟩ := drop a large
  obtain ⟨c,hc⟩ := u.peak t hi hj
  refine ⟨_,c,hc,?_⟩
  have bnd := c.quotient_height ((t.orbitMonomial_unit (cellBox i j) n u).power t.source (n * q))
    (t.orbitMonomial_unit one n u) a t.source (u.peak_product t i j)
  ipra_derive [bnd,small]
  exact lt_of_le_of_lt bnd small

#print axioms UnitColumn.quotient_height
#print axioms SeedUnits.peak_shortening

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
