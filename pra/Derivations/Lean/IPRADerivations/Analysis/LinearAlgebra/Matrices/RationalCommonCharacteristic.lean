import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyHamilton

/-! # A common annihilator from equal power traces

Equal traces through the dimension determine each characteristic
coefficient. The two coefficient programs give identical partial
Horner evaluations on any square argument. In particular, the
characteristic polynomial of the first matrix annihilates the second. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd zeroMat)
open RationalCyclicAction (sameTraces subst_sameTraces embedded_traces)
open RationalMatrixAlgebra (matMul subst_matMul matEq_trans matEq_of_eq)
open RationalMatrixHorner (scalarHorner subst_scalarHorner scalarHorner_succ scalarBody
  horner term_succ term_zero)
open RationalMatrixScaling (subst_scalarMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m i j : PTm n}

theorem coeff_of_traces (h : Γ ⊢[PRAAx] sameTraces A B m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] coeff A m j ≐ coeff B m j :=
  congrFst (GaussianCharacteristicVariation.coefficient_of_traces (embedded_traces h) hj)

theorem coefficients_of_traces (h : Γ ⊢[PRAAx] sameTraces A B m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] inst2 coefficients j (pairT A m) ≐ inst2 coefficients j (pairT B m) :=
  ipra_chain [coefficients_at A m j,coeff_of_traces h hj,← coefficients_at B m j]

private theorem initial (F : PTm 2) (X r d y : PTm n) :
    Γ ⊢[PRAAx] scalarHorner F X r d y zero ≐
      matAdd (zeroMat r r) (matMul (zeroMat r r) X r r r) r r := by
  unfold scalarHorner horner
  let x := pairT r (pairT d y)
  have lo := zero_le (Γ := Γ) (succ d)
  have hi := Common.one_le_succ (Γ := Γ) d
  refine (term_succ (scalarBody F) (var 1) r x X zero (q := zero) lo hi).eqTrans ?_
  ipra_rw [term_zero (scalarBody F) (var 1) r x X lo lo,
    term_zero (scalarBody F) (var 1) r x X lo hi] using [subst_matAdd,subst_matMul]

theorem scalarHorner_of_traces (X r : PTm n) (h : Γ ⊢[PRAAx] sameTraces A B m)
    (hi : Γ ⊢[PRAAx] le i (succ m)) :
    Γ ⊢[PRAAx] scalarHorner coefficients X r m (pairT A m) i ≐
      scalarHorner coefficients X r m (pairT B m) i := by
  ipra_induct_upto i (trivial) using [subst_scalarHorner,subst_pairT]
  · exact (initial _ _ _ _ _).eqTrans (initial _ _ _ _ _).eqSymm
  ipra_step [ih,hj] with [h,hi] using [subst_sameTraces,subst_scalarHorner,subst_pairT]
  ipra_scope j sh Δ shifting [X,r,A,B,m]
  have hjm := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  ipra_rw [scalarHorner_succ coefficients X' r' (pairT A' m') hjm,
    scalarHorner_succ coefficients X' r' (pairT B' m') hjm,coefficients_of_traces h hjm,ih]
    using [subst_matAdd,subst_scalarMat,subst_matMul]

theorem common_characteristic (h : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] monicAnnihilator coefficients B m m (pairT A m) :=
  .andI (coefficients_monic A m) (matEq_trans
    (matEq_of_eq (scalarHorner_of_traces B m h (le_refl (succ m)))) (cayley_hamilton B m))

#print axioms coeff_of_traces
#print axioms coefficients_of_traces
#print axioms scalarHorner_of_traces
#print axioms common_characteristic

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
