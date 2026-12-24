import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableRatio
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScalePower
import IPRADerivations.Foundations.GeneratedModels.BoxCellWeight
import IPRADerivations.Foundations.GeneratedModels.BoxFullWeight

/-! # Balanced multipliers concentrated at a single cell -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory scaleBox box_sum_scaleBox
  cellBox box_sum_cell box_sum_full)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q : PTm 1}

/-- Concentrate the full weight at one cell, and divide by the product over all cells. -/
def peakMultiplier (p : OrderProgram) (S n q : PTm 1) (V : PTm 2) (i j : PTm 1) :=
  tableRatio p S n q V (scaleBox (n * q) (cellBox i j)) one

theorem SeedUnits.peak (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    {i j : PTm 1} (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    UnitColumn M x p (peakMultiplier p S n q V i j) ∧
    BalancedOrbit M x p S n q V (peakMultiplier p S n q V i j) := by
  refine ⟨(u.table_ratio t _ _).1,u.balanced_ratio t ?_⟩
  ipra_derive [a := box_sum_scaleBox (M := M) (x := x) (n * q) (cellBox i j) n q,
    b := box_sum_cell hi hj,c := box_sum_full (M := M) (x := x) n q]
  exact a.eqTrans ((congrMul (.eqRefl _) b).eqTrans
    ((Common.mul_one_right' _).eqSymm.eqTrans c.eqSymm))

theorem SeedUnits.peak_product (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (i j : PTm 1) :
    matEq (algMul p.E p.d (peakMultiplier p S n q V i j)
      (orbitMonomial V one p.E p.e S p.d q n (var 0)))
      (powerValue p.E p.e p.d (orbitMonomial V (cellBox i j) p.E p.e S p.d q n (var 0)) (n * q))
      p.d one ∈ theory M x := by
  ipra_derive [a := (u.table_ratio t (scaleBox (n * q) (cellBox i j)) one).2,
    b := t.scale_power V (cellBox i j) q (n * q)]
  exact matEq_trans a b

#print axioms SeedUnits.peak
#print axioms SeedUnits.peak_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
