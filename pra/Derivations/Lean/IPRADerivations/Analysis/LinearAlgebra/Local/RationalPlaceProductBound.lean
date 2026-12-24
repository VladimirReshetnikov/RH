import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePrefixTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProductDetection

/-! # Evaluation and uniform height bounds for the full product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlacePrefix (coefficient budget_end)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {V : PTm 2}
variable {S n q c X A Q D R L i j k m a v w : PTm 1}

/-- Retain the evaluation of the exceptional cell. Discarding it here
would lose the inequality that gives the lower bound on its peak. -/
theorem OrbitEstimate.product (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    le (pw X (n*q) * g.size p.d i j (orbitValue p S n q V one))
      (coefficient c (n*q) * (Q + (n*q) * X * g.size p.d i j (peakCell p S n q V i j))) ∈
      theory M x := by
  ipra_derive [all := h.table hi hj]
  exact le_trans all.andE₂ (budget_end _ _ _ _ _ _)

def orbitHeight {n : ℕ} (c r : PTm n) := c * coefficient c r * (one + r*c)

ipra_subst orbitHeight [PlacePrefix.subst_coefficient]

/-- This bound on the height of the full product uses neither the
precision nor the scale separating the places. -/
theorem OrbitEstimate.full_height (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hr : le one (n*q) ∈ theory M x) (eq : (Q ≐ c*R) ∈ theory M x) :
    le (unitSize p.d p.D (orbitValue p S n q V one)) (orbitHeight c (n*q)) ∈ theory M x := by
  apply h.cmp.size_le (h.action.orbitMonomial_unit one n h.units)
    (F := coefficient c (n*q) * (one + n*q*c) * Q)
  · intro i j hi hj
    rw [PlaceRows.size_at]
    exact (h.bounds i j hi hj).product_upper hi hj h.scale hr h.factor (h.product hi hj)
  · change le _ (R * orbitHeight c (n*q)) ∈ theory M x
    ipra_derive [eq]
    unfold orbitHeight
    exact Order.le_of_eq ((congrMul (.eqRefl _) eq).eqTrans (by ipra_ring))

/-- The lower bounds now use only the numerical margins and the
hypotheses on the individual cells. -/
theorem OrbitEstimate.lower_bounds (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hr : le one (n*q) ∈ theory M x) (eq : (Q ≐ c*R) ∈ theory M x)
    (sep : lt L (X*R) ∈ theory M x)
    (room : le (two * D * orbitHeight c (n*q) * inverseCost p (orbitHeight c (n*q))) R ∈ theory M x)
    (gap : le (two * productFactor p (orbitHeight c (n*q)) c * coefficient c (n*q)) X ∈ theory M x) :
    let G := productFactor p (orbitHeight c (n*q)) c
    le Q (G * g.size p.d i j (orbitValue p S n q V one)) ∈ theory M x ∧
      le (Q * pw X (pred (n*q))) (two * G * coefficient c (n*q) * (n*q) *
        g.size p.d i j (peakCell p S n q V i j)) ∈ theory M x :=
  (h.bounds i j hi hj).lower_bounds (h.action.orbitMonomial_unit _ n h.units)
    (h.action.orbitMonomial_unit one n h.units) h.action.source h.cmp hi hj h.scale hr sep eq
    (h.full_height hr eq) room gap (h.product hi hj)

#print axioms OrbitEstimate.product
#print axioms OrbitEstimate.full_height
#print axioms OrbitEstimate.lower_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
