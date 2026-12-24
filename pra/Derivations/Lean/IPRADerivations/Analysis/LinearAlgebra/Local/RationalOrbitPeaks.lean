import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakOrbitScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceProductBound

/-! # All five peak tests at the output scale -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlacePrefix (coefficient)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {V : PTm 2}
variable {S n q c X A D R L K Y Z B H : PTm 1}

theorem PlaceRows.sizes_at (g : PlaceRows) (d K X Z B i j v : PTm 1) :
    (g.sizes d K X Z B).atCell i j v = g.size d i j v :=
  g.size_at d (K*(X*Z)) (X*Z) (K*K*(X*Z)) (two*two*(K*(X*Z)*B)) i j v

/-- Use the stronger comparison with constant c for the product.
Only the final bounds have to be expressed with the larger K. -/
theorem OrbitEstimate.peaks
    (h : OrbitEstimate M x p S n q V g c X A (K*(X*Z)) D R L)
    (hr : le one (n*q) ∈ theory M x) (eq : (K*(X*Z) ≐ c*R) ∈ theory M x)
    (sep : lt L (X*R) ∈ theory M x)
    (room : le (two * D * orbitHeight c (n*q) * inverseCost p (orbitHeight c (n*q))) R ∈ theory M x)
    (gap : le (two * productFactor p (orbitHeight c (n*q)) c * coefficient c (n*q)) X ∈ theory M x)
    (tail : (pw X (pred (n*q)) ≐ X*Y) ∈ theory M x)
    (ck : le c K ∈ theory M x) (gk : le (productFactor p (orbitHeight c (n*q)) c) K ∈ theory M x)
    (pk : le (two * productFactor p (orbitHeight c (n*q)) c * coefficient c (n*q) * (n*q)) K ∈ theory M x)
    (height : le (orbitHeight c (n*q)) H ∈ theory M x) :
    PlacePeaks M x p S n q V (g.sizes p.d K X Z B) (scaledPeaks K X Y Z H) := by
  have k := ipra_fact [hc := h.positive,ck] => le_trans hc ck
  have l := ipra_fact [fac := h.factor,ck] => le_trans fac (mul_le_mul_right _ ck)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    rw [PlaceRows.sizes_at]
    ipra_derive [k,pk,tail,bound := (h.lower_bounds hi hj hr eq sep room gap).2]
    exact OrbitScale.high k pk (le_congr (congrMul (.eqRefl _) tail) (.eqRefl _) bound)
  · intro i j hi hj a b ha hb
    rw [PlaceRows.sizes_at]
    ipra_derive [l,tail,bound := (h.bounds i j hi hj).cap a b ha hb]
    exact OrbitScale.cap l (le_congr (.eqRefl _) (congrMul (.eqRefl _) tail) bound)
  · intro i j hi hj a b ha hb
    rw [PlaceRows.sizes_at]
    refine ((h.bounds i j hi hj).other a b ha hb).imp id ?_
    intro bound
    exact ipra_fact [hx := h.scale,l,bound] => OrbitScale.other hx l bound
  · exact ipra_fact [full := h.full_height hr eq,height] => le_trans full height
  · intro i j hi hj
    rw [PlaceRows.sizes_at]
    ipra_derive [k,gk,bound := (h.lower_bounds hi hj hr eq sep room gap).1]
    exact OrbitScale.all k gk bound

#print axioms PlaceRows.sizes_at
#print axioms OrbitEstimate.peaks

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
