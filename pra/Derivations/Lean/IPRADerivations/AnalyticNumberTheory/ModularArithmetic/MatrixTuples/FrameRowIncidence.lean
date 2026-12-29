import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineCounts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankelBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwinerCount

/-! # Counting columns on which a given row takes value one

Transposition turns U z = I into a fiber of the single column Uᵀ.
Any coordinate with value one supplies the retraction. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (identifies_sum)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (classBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t i U : PTm n}

def rowIncidenceData (p t U : PTm n) := pairT p (pairT t U)

def rowIncidence : PTm 2 :=
  let p := fstT (var 1)
  let d := sndT (var 1)
  eqb (mul p one (fstT d) one (sndT d) (var 0)) (unit p one)

ipra_subst rowIncidenceData

theorem rowIncidence_at (p t U z : PTm n) :
    Γ ⊢[PRAAx] inst2 rowIncidence z (rowIncidenceData p t U) ≐
      eqb (mul p one t one U z) (unit p one) := by
  ipra_eval [rowIncidence,rowIncidenceData,subst_eqb,subst_mul,subst_unit]

theorem rowIncidence_transpose (t U z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] inst2 rowIncidence z (rowIncidenceData p t U) ≐
      inst2 (classBody frameValue) (transpose p t one z)
        (pairT (unit p one) (dims p one t one (transpose p one t U))) := by
  refine (rowIncidence_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (frameFiberBit_at _ _ _ _ _ _ _).eqSymm)
  exact Common.congrEqb ((transpose_one hp (mul_lt _ _ _ _ _ hp)).eqSymm.eqTrans
    (transpose_mul _ _ _ _ _ hp)) (.eqRefl _)

theorem row_incidence_count (t U : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] ap2 (sumF rowIncidence) (pw p t) (rowIncidenceData p t U) ≐
      frameFiberCount p one t one (transpose p one t U) (unit p one) := by
  refine (congrAp2 _ (row_size p t).eqSymm (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (frameFiberCount_sum _ _ _ _ _ _).eqSymm)
  refine identifies_sum (.andI (transpose_permutation one t hp) ?_)
  ipra_enter [_hz] with [hp] using
    [subst_size,subst_shape,subst_dims,subst_inst2,subst_rowIncidenceData,subst_unit,subst_transpose]
  exact (rowIncidence_transpose _ _ _ hp).eqTrans
    (congrInst2 _ (readTranspose_at _ _ _ _).eqSymm (.eqRefl _))

theorem unit_one_lt (hp : Γ ⊢[PRAAx] le one p) : Γ ⊢[PRAAx] lt (unit p one) p :=
  lt_congr (.eqRefl _) ((row_size p one).eqTrans (Common.pw_one p)) (unit_lt _ hp)

theorem row_incidence_sum (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (hU : Γ ⊢[PRAAx] entry p one U zero i ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF rowIncidence) (pw p t) (rowIncidenceData p t U) ≐ pw p (pred t) := by
  have h := le_trans Common.one_le_two hp
  exact (row_incidence_count t U h).eqTrans (row_value_count hp hi hU (unit_one_lt h))

theorem row_incidence_sum_of_mul (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (hU : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    Γ ⊢[PRAAx] ap2 (sumF rowIncidence) (pw p t) (rowIncidenceData p t U) ≐ pw p (pred t) := by
  refine row_incidence_sum hp hi ((mul_basis_one U hp (le_refl one) hi).eqSymm.eqTrans ?_)
  ipra_rw [hU] using [subst_entry]
  exact (unit_at hp (le_refl one) (le_refl one)).eqTrans (eqb_of_eq (.eqRefl zero))

#print axioms rowIncidence_at
#print axioms row_incidence_count
#print axioms row_incidence_sum
#print axioms row_incidence_sum_of_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
