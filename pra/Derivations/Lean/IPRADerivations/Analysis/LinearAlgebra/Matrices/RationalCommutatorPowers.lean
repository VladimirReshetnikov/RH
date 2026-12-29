import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Trace moments of the commutator

One step of the commutator advances the exponent on either the
first or the second factor, with opposite signs. The recursion
uses exact rational traces and needs no binomial coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalCyclicAction (power subst_power power_zero power_succ commute_power)
open RationalDivision (subtract subtract_congr)
open RationalKroneckerProduct (matKron_congr_matEq matMul_matKron matTrace_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matTrace subst_matTrace matTrace_transpose
  matTrace_congr_matEq matTrace_mul_cyclic matMul_sub_left matMul_sub_right matSub_congr_matEq
  matTrace_sub)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commutator (A m : PTm n) := matSub (left A m) (right A m) (m*m) (m*m)

def shiftedPair (A X Y m i j : PTm n) :=
  pair (matMul X (power A m i) m m m) (matMul (power A m j) Y m m m) m

def moment (A X m i : PTm n) := matTrace (matMul X (power A m i) m m m) m

def mixed (A X Y m i j k : PTm n) :=
  let d := m*m
  matTrace (matMul (shiftedPair A X Y m i j) (power (commutator A m) d k) d d d) d

ipra_subst commutator [subst_matSub,subst_left,subst_right,PTm.subst_mul]
ipra_subst shiftedPair [subst_pair,subst_matMul,subst_power]
ipra_subst moment [subst_matTrace,subst_matMul,subst_power]
ipra_subst mixed [subst_matTrace,subst_matMul,subst_power,subst_shiftedPair,subst_commutator,PTm.subst_mul]

theorem mixed_zero (A X Y m i j : PTm n) :
    Γ ⊢[PRAAx] mixed A X Y m i j zero ≐ multiply (moment A X m i) (moment A Y m j) := by
  dsimp only [mixed]
  ipra_rw [power_zero] using [subst_matTrace,subst_matMul]
  refine (matTrace_congr_matEq (matMul_id_right _ _ _)).eqTrans ?_
  unfold shiftedPair pair
  exact (matTrace_matKron _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) ((matTrace_transpose _ _).eqTrans (matTrace_mul_cyclic _ _ _ _)))

theorem advance_left (A X Y m i j : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (shiftedPair A X Y m i j) (left A m) d d d)
      (shiftedPair A X Y m (succ i) j) d d := by
  dsimp only [shiftedPair,pair,left]
  refine matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq ?_ (matMul_id_right _ _ _))
  have step := commute_power i (A := A) (T := A) (m := m) (Γ := Γ) (matEq_refl _ _ _)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matMul_congr_right _ _ _ _ (matEq_trans (matEq_symm step) (matEq_of_eq (power_succ _ _ _).eqSymm)))

theorem advance_right (A X Y m i j : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (shiftedPair A X Y m i j) (right A m) d d d)
      (shiftedPair A X Y m i (succ j)) d d := by
  dsimp only [shiftedPair,pair,right]
  refine matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq (matMul_id_right _ _ _) ?_)
  refine matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _)) (transpose_congr_matEq ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left _ _ _ _ (matEq_of_eq (power_succ _ _ _).eqSymm))

theorem mixed_succ (A X Y m i j k : PTm n) :
    Γ ⊢[PRAAx] mixed A X Y m i j (succ k) ≐
      subtract (mixed A X Y m (succ i) j k) (mixed A X Y m i (succ j) k) := by
  let d := m*m
  have e := matEq_trans (matMul_sub_right (shiftedPair A X Y m i j) (left A m) (right A m) d d d)
    (matSub_congr_matEq (advance_left (Γ := Γ) A X Y m i j) (advance_right A X Y m i j))
  dsimp only [mixed]
  ipra_rw [power_succ] using [subst_matTrace,subst_matMul]
  refine Prf.eqTrans (matTrace_congr_matEq ?_) (matTrace_sub _ _ _)
  exact ipra_chain matEq_trans [matEq_symm (matMul_assoc _ _ _ _ _ _ _),
    matMul_congr_left _ _ _ _ e, matMul_sub_left _ _ _ _ _ _]

#print axioms mixed_zero
#print axioms advance_left
#print axioms advance_right
#print axioms mixed_succ

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
