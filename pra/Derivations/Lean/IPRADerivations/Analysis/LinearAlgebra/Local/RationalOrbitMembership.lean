import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledOrbitShift

/-! # A stable ideal contains the orbit sums of its columns

At scale one the telescoping relation gives the step H_{i+1} = P H_i + I.
This only requires stability under P itself. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCyclicProduct (scaledOrbit subst_scaledOrbit scaledOrbit_zero scaledOrbit_succ
  scaledOrbit_integer scaledOrbit_shift)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat_congr_matEq scaleMat_one)
open RationalSignedInteger (natCode_congr)

theorem scaledOrbit_step_one {n : ℕ} {Γ : List (Fm PTm n)} (P d i : PTm n) :
    Γ ⊢[PRAAx] matEq (scaledOrbit P d one (succ i))
      (matAdd (matMul P (scaledOrbit P d one i) d d d) (identityMat d) d d) d d := by
  refine matEq_trans (matEq_of_eq (scaledOrbit_succ P d one i))
    (matEq_trans (matEq_symm (scaledOrbit_shift P d one i)) ?_)
  refine matAdd_congr_matEq (matEq_refl _ _ _) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr (pw_base_one i)))
    (matEq_refl _ _ _)) (scaleMat_one _ _ _)

theorem scaledOrbit_maps {M : PRAModel} {x : M.V} {E e d D L P : PTm 1} (n : PTm 1)
    (ord : orderData E e d D ∈ theory M x) (src : fullIdeal E L d ∈ theory M x)
    (ip : integerRect P d d ∈ theory M x) (map : MapsIdeal M x L L d P) :
    MapsIdeal M x L L d (scaledOrbit P d one n) := by
  refine maps_from_zero (scaledOrbit P d one)
    (scaledOrbit (Syn.shift P) (Syn.shift d) one (var 0)) n ord src ?_ ?_ ?_ ?_
  · intro i
    simp only [subst_scaledOrbit,Syn.subst_inst_shift,InductTactics.subst_one,Syn.subst_var,Syn.inst_zero]
  · ipra_derive []
    exact scaledOrbit_zero _ _ _
  · intro i _
    exact ipra_fact [ip] => scaledOrbit_integer one i ip
  · intro i _ X z ih iy
    refine ((map ih).add ord src z).congr ord src iy ?_
    ipra_derive []
    refine matEq_symm (matEq_trans (matMul_congr_left X d d one (scaledOrbit_step_one P d i)) ?_)
    exact matEq_trans (matMul_add_left _ _ _ _ _ _)
      (matAdd_congr_matEq (matMul_assoc _ _ _ _ _ _ _) (matMul_id_left _ _ _))

#print axioms scaledOrbit_step_one
#print axioms scaledOrbit_maps

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
