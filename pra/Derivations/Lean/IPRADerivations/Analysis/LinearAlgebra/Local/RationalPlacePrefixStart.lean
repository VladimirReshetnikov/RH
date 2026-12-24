import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakCellIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProductPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceProducts

/-! # Initial height and evaluation bounds for the orbit product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox)
open PlacePrefix (budget_zero)

/-- Common bounds for estimating the orbit product one cell at a time. -/
structure OrbitEstimate (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n q : PTm 1) (V : PTm 2) (g : PlaceRows) (c X A Q D R L : PTm 1) : Prop where
  action : PeriodicAction M x p S n
  units : SeedUnits M x p V q
  cmp : PlaceComparison M x p n q (gaussianSizes (g.read p.d) Q R (c*Q) (Q*D))
  bounds : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    SeedEnvelope M x g n q p.d (n*q) X L i j (peakCell p S n q V i j)
  positive : le one c ∈ theory M x
  scale : le one X ∈ theory M x
  cost : le one A ∈ theory M x
  identity : le (unitSize p.d p.D p.e) c ∈ theory M x
  factor : le L (c*Q) ∈ theory M x
  height : le (L * pw X (pred (n*q))) (R*A) ∈ theory M x
  precision : le (pw X (n*q) * D * c * pw A (n*q)) Q ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {V : PTm 2}
variable {S n q c X A Q D R L i j k m a v w : PTm 1}

theorem OrbitEstimate.cell_size (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    le (unitSize p.d p.D (peakCell p S n q V i j)) A ∈ theory M x := by
  apply h.cmp.size_le (h.action.orbitMonomial_unit _ n h.units) _ h.height
  simp only [PlaceRows.size_at]
  exact (h.bounds i j hi hj).cap

theorem OrbitEstimate.start (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    prefixBound c A Q X (i*q+j) (g.size p.d i j (peakCell p S n q V i j)) zero
      (unitSize p.d p.D (orbitValue p S n q V (cutBox one q zero)))
      (g.size p.d i j (orbitValue p S n q V (cutBox one q zero))) ∈ theory M x := by
  have id := UnitColumn.identity h.action.source
  have small := h.cmp.small id hi hj
  rw [PlaceRows.size_at] at small
  apply (prefixBound_iff g i j (h.action.orbitMonomial_unit _ n h.units) id
    (h.action.cut_value_zero V one q)).mpr
  ipra_derive [small,cap := h.identity]
  refine .andI (le_congr (.eqRefl _) (Prf.eqSymm ?_) cap) ?_
  · exact (congrMul (.eqRefl _) (pw_zero A)).eqTrans (Common.mul_one_right c)
  · refine le_congr ((congrMul (pw_zero X) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
      (budget_zero _ _ _ _ _).eqSymm ?_
    exact le_trans small (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (c*Q) cap))

#print axioms OrbitEstimate.cell_size
#print axioms OrbitEstimate.start

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
