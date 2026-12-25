import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEvenPrefix

/-! # Reading a real row in an orbit block -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalSignedTranspose (evenPrefix subst_evenPrefix)
open RationalCyclicAction (power_zero)
open RationalSignedTranspose (prefix_succ)

variable {M : PRAModel} {x : M.V} {U V : PTm 2} {S d G n q i j : PTm 1}

theorem PlaceRows.stacked.orbit_step (s : (PlaceRows.orbit U V S d).stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    matEq (evenPrefix G d (succ (i*q+j)))
      (matAdd (evenPrefix G d (i*q+j))
        (matMul (inst2 U j (var 0)) (power S d i) one d d) one d) one d ∈ theory M x := by
  have row := (s i j hi hj).1
  rw [PlaceRows.orbit_real] at row
  ipra_derive [row,hi,hj,dim]
  have len := (dim.eqTrans (mul_comm _ _)).eqSymm
  have b := Order.mul_add_lt_mul hi hj
  exact prefix_succ (lt_congr (.eqRefl _) len (Order.mul_add_lt_mul b Common.one_le_two))
    (lt_congr (.eqRefl _) len (Order.mul_add_lt_mul b (le_refl two))) row

theorem PlaceRows.stacked.orbit_first (s : (PlaceRows.orbit U V S d).stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x)
    (hn : le one n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    matEq (evenPrefix G d (succ j))
      (matAdd (evenPrefix G d j) (inst2 U j (var 0)) one d) one d ∈ theory M x := by
  have h := s.orbit_step dim (i := zero) hn hj
  ipra_derive [h]
  ipra_rw [zero_mul q,zero_add j,power_zero] at h using
    [subst_matEq,subst_evenPrefix,subst_matAdd,subst_matMul]
  exact matEq_trans h (by ipra_mat_expr)

#print axioms PlaceRows.stacked.orbit_step
#print axioms PlaceRows.stacked.orbit_first

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
