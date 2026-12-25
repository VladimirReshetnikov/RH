import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRowSum
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Summing the real rows in one orbit block -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalSignedTranspose (evenPrefix subst_evenPrefix)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalOrthogonalBasis (matEqB)
open RationalSignedTranspose (prefix_zero)

variable {M : PRAModel} {x : M.V} {U V : PTm 2} {S d G n q i j : PTm 1}

/-- One translated block adds the first block multiplied by the
corresponding power of the action. -/
theorem PlaceRows.stacked.orbit_block (s : (PlaceRows.orbit U V S d).stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x)
    (hi : lt i n ∈ theory M x) :
    matEq (evenPrefix G d (succ i*q))
      (matAdd (evenPrefix G d (i*q)) (matMul (evenPrefix G d q) (power S d i) one d d) one d)
      one d ∈ theory M x := by
  let D := evenPrefix G d
  let R := power S d i
  let h := Syn.shift d
  let A := evenPrefix (Syn.shift G) h (Syn.shift i*Syn.shift q + var 0)
  let B := matAdd (Syn.shift (D (i*q)))
    (matMul (evenPrefix (Syn.shift G) h (var 0)) (Syn.shift R) one h h) one h
  have test : BoundedTest (matEq A B one h) := ⟨matEqB A B one h,fun _ _ => Iff.rfl⟩
  suffices sum : matEq (D (i*q+q)) (matAdd (D (i*q)) (matMul (D q) R one d d) one d)
      one d ∈ theory M x by
    ipra_derive [sum]
    ipra_rw [succ_mul i q] using [subst_matEq,subst_evenPrefix]
    exact sum
  refine bounded_induction (M := M) (x := x)
    (P := fun j => matEq (D (i*q+j)) (matAdd (D (i*q)) (matMul (D j) R one d d) one d)
      one d ∈ theory M x) q test ?_ ?_ ?_
  · intro j
    simp only [A,B,h,D,subst_matEq,subst_matAdd,subst_matMul,subst_evenPrefix,PTm.subst_add,PTm.subst_mul,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,InductTactics.subst_one]
  · unfold D
    ipra_derive []
    ipra_rw [add_zero] using [subst_matEq,subst_evenPrefix]
    ipra_mat_expr [prefix_zero G d]
  · intro j hj ih
    have hn := ipra_fact [hi] => le_trans (Common.one_le_succ i) hi
    have step := s.orbit_step dim hi hj
    have first := s.orbit_first dim hn hj
    unfold D R at ih ⊢
    ipra_derive [ih,step,first]
    ipra_rw [add_succ (i*q) j] using [subst_matEq,subst_evenPrefix]
    refine matEq_trans step ?_
    ipra_mat_expr [ih,first]

#print axioms PlaceRows.stacked.orbit_block

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
