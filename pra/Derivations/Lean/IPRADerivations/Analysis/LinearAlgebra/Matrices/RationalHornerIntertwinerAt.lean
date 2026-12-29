import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAxisPrecision
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerIntertwiner

/-! # An intertwiner from a modular annihilator

The first column of the Horner map is exact. The only error in the
intertwiner occurs in its last column, where the annihilator is
applied to an integral vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalColumnList (axis subst_axis sameOnAxesAt)
open RationalCyclicAction (standard_column)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_mul_left)
open RationalMatrixTraceAndProjectors (matSub matSub_common_right matSub_eq_of_add matMul_sub_right)
open RationalMatrixValuation (modAt subst_modAt eqAt symmAt congrAt rightAt of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k A m d y j v : PTm n}

def monicAnnihilatorAt (F : PTm 2) (p k A m d y : PTm n) :=
  inst2 F zero y ≐ scalarOne ⋏ modAt p k (scalarHorner F A m d y (succ d)) (zeroMat m m) m m

ipra_subst monicAnnihilatorAt [subst_inst2,subst_scalarOne,subst_modAt,subst_scalarHorner,subst_zeroMat]

theorem prefixMap_firstAt (v : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y) :
    Γ ⊢[PRAAx] matEq (matMul (prefixMap F A m d y v) (axis d zero) m d one) v m one :=
  matEq_trans (prefixMap_column F A m y v hd) (matEq_trans
    (matMul_congr_left v m m one (scalarHorner_monic A m d kill.andE₁)) (matMul_id_left _ _ _))

theorem prefixMap_nextAt (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j d)
    (iv : Γ ⊢[PRAAx] integralRect p v m one)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y) :
    let t := condVal (eqb (succ j) d) (zeroMat d one) (axis d (succ j))
    Γ ⊢[PRAAx] modAt p k (matMul (prefixMap F A m d y v) t m d one)
      (matMul (scalarHorner F A m d y (succ (succ j))) v m m one) m one := by
  ipra_cases (lt_or_eq_of_le hj) as [low,last] with [hp,iv,kill]
  · ipra_rw [condVal_zero (eqb_of_ne (Common.ne_of_lt low))] using [subst_modAt,subst_matMul]
    exact eqAt hp (prefixMap_column F A m y v low)
  ipra_rw [condVal_one (eqb_of_eq last),last] using [subst_modAt,subst_matMul,subst_scalarHorner]
  exact symmAt hp (congrAt hp (rightAt hp kill.andE₂ iv) (matEq_refl _ _ _)
    (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (matMul_zero_right _ _ _ _))))

private theorem sub_commonAt {B r : PTm n} (C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] modAt p k A B m r) :
    Γ ⊢[PRAAx] modAt p k (matSub A C m r) (matSub B C m r) m r :=
  of_equal hp (matSub_common_right A B C m r) h

theorem prefixMap_shiftAt (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j d)
    (iv : Γ ⊢[PRAAx] integralRect p v m one)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y) :
    let X := prefixMap F A m d y v
    let C := hornerCompanion F d y
    Γ ⊢[PRAAx] modAt p k (matMul (matMul A X m m d) (axis d j) m d one)
      (matMul (matMul X C m d d) (axis d j) m d one) m one := by
  intro X C
  have col := matEq_trans (standard_column C d d j hj) (hornerCompanion_column F y hj)
  have head := prefixMap_firstAt v (le_trans (Common.one_le_succ j) hj) kill
  have a := matEq_trans (matMul_assoc A X (axis d j) m m d one)
    (matMul_congr_right A m m one (prefixMap_column F A m y v hj))
  let c := matMul X (scaleMat (inst2 F (succ j) y) (axis d zero) d one) m d one
  refine symmAt hp (congrAt hp (sub_commonAt c hp (prefixMap_nextAt hp hj iv kill))
    (matEq_trans (matMul_assoc X C (axis d j) m d d one)
      (matEq_trans (matMul_congr_right X m d one col) (matMul_sub_right _ _ _ _ _ _))) ?_)
  exact matEq_trans (matSub_eq_of_add (scalarHorner_vector_step F A m y v hj)
    (matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) head)))
    (matEq_symm a)

theorem prefixMap_intertwinesAt (v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (iv : Γ ⊢[PRAAx] integralRect p v m one)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y) :
    let X := prefixMap F A m d y v
    Γ ⊢[PRAAx] modAt p k (matMul A X m m d) (matMul X (hornerCompanion F d y) m d d) m d := by
  dsimp only
  apply sameOnAxesAt.equal hp
  unfold sameOnAxesAt
  ipra_enter [hj] with [hp,iv,kill] using [subst_prime,subst_integralRect,subst_monicAnnihilatorAt,
    subst_modAt,subst_matMul,subst_prefixMap,subst_hornerCompanion,subst_axis]
  exact prefixMap_shiftAt hp hj iv kill

#print axioms prefixMap_firstAt
#print axioms prefixMap_nextAt
#print axioms prefixMap_shiftAt
#print axioms prefixMap_intertwinesAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
