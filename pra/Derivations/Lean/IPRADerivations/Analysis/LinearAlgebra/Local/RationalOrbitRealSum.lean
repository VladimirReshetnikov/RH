import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitBlockSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledOrbitSum

/-! # Factoring the sum of the real rows through the orbit sum -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalBlockTriangular (subst_matAdd)
open RationalMatrixAlgebra
open RationalSignedTranspose (evenPrefix subst_evenPrefix)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalOrthogonalBasis (matEqB)
open RationalSignedTranspose (prefix_zero)

open RationalCyclicProduct (scaledOrbit scaledOrbit_zero scaledOrbit_succ subst_scaledOrbit)
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixDistributivity (matMul_add_right)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalSignedTranspose (evenRow)

variable {M : PRAModel} {x : M.V} {U V : PTm 2} {S d G n q i j : PTm 1}

/-- Summing all real rows is equivalent to evaluating the sum of
the first block on the orbit sum of the input column. -/
theorem PlaceRows.stacked.orbit_sum (s : (PlaceRows.orbit U V S d).stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x) :
    matEq (matMul (evenRow d) G one d d)
      (matMul (evenPrefix G d q) (scaledOrbit S d one n) one d d) one d ∈ theory M x := by
  let R := evenPrefix G d q
  let h := Syn.shift d
  let A := evenPrefix (Syn.shift G) h (var 0*Syn.shift q)
  let B := matMul (Syn.shift R) (scaledOrbit (Syn.shift S) h one (var 0)) one h h
  have test : BoundedTest (matEq A B one h) := ⟨matEqB A B one h,fun _ _ => Iff.rfl⟩
  suffices sum : matEq (evenPrefix G d (n*q)) (matMul R (scaledOrbit S d one n) one d d)
      one d ∈ theory M x by
    unfold evenPrefix at sum
    ipra_derive [sum,dim]
    have eq := (dim.eqTrans (mul_comm _ _)).eqSymm
    ipra_rw [eq] at sum using [subst_matEq,subst_matMul]
    exact sum
  refine bounded_induction (M := M) (x := x)
    (P := fun i => matEq (evenPrefix G d (i*q)) (matMul R (scaledOrbit S d one i) one d d)
      one d ∈ theory M x) n test ?_ ?_ ?_
  · intro i
    simp only [A,B,h,subst_matEq,subst_evenPrefix,subst_matMul,subst_scaledOrbit,
      PTm.subst_mul,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,InductTactics.subst_one]
  · ipra_derive []
    ipra_rw [zero_mul,scaledOrbit_zero] using [subst_matEq,subst_evenPrefix,subst_matMul]
    exact matEq_trans (prefix_zero G d) (by ipra_mat_expr)
  · intro i hi ih
    unfold R at ih ⊢
    ipra_derive [ih,step := s.orbit_block dim hi]
    ipra_rw [scaledOrbit_succ] using [subst_matEq,subst_matMul]
    refine matEq_trans step ?_
    refine matEq_trans ?_ (matEq_symm (matMul_add_right _ _ _ _ _ _))
    refine matAdd_congr_matEq (matEq_trans ih ?_) (matEq_refl _ _ _)
    exact matMul_congr_right _ _ _ _ (matEq_symm (scaleMat_one _ _ _))

#print axioms PlaceRows.stacked.orbit_sum

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
