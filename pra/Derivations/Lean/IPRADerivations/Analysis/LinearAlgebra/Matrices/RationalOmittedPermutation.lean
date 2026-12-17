import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexValues
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightAggregate

/-! # Move the discarded terms between two samples

A bounded map with a left inverse on the failed tests preserves
the total discarded weight if it carries each original weight to
an equal value. No action is needed on retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (condVal_zero condVal_one)
open RationalPermutationSum

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B W p q : PTm 2} {I i j k z u : PTm n}

def screenBit (A B : PTm 2) := eqb A B

theorem bit_at (A B : PTm 2) (k z : PTm n) :
    inst2 (screenBit A B) k z = eqb (inst2 A k z) (inst2 B k z) := by
  simp only [screenBit,inst2,subst_eqb]

def transfers (A B W p q : PTm 2) (I i j z u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift I) ⟶
    neg (inst2 A (var 0) (Syn.shift z) ≐ inst2 B (var 0) (Syn.shift z)) ⟶
    let l := inst2 p (var 0) (Syn.shift u)
    lt l (Syn.shift I) ⋏ neg (inst2 A l (Syn.shift z) ≐ inst2 B l (Syn.shift z)) ⋏
      inst2 q l (Syn.shift u) ≐ var 0 ⋏
      rationalEq (weightAt W l (Syn.shift j) (Syn.shift z))
        (weightAt W (var 0) (Syn.shift i) (Syn.shift z)))

ipra_subst transfers [Syn.shift_subst,Syn.subst_shift,neg,subst_inst2,subst_weightAt,subst_rationalEq]

private theorem miss_of_bit (off : Γ ⊢[PRAAx] inst2 (screenBit A B) k z ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 A k z ≐ inst2 B k z) := by
  rw [bit_at] at off
  exact .impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans off.wk))

theorem failed_fiber (h : Γ ⊢[PRAAx] transfers A B W p q I i j z u) :
    Γ ⊢[PRAAx] fiberLaw (screenBit A B) p q I zero z u := by
  unfold fiberLaw
  ipra_enter [hk,off] using [subst_inst2]
  have src := (h.allOpen.wk.wk.impE hk).impE (miss_of_bit off)
  rw [bit_at A B (inst2 p _ _)]
  exact .andI src.andE₁ (.andI (eqb_of_ne src.andE₂.andE₁) src.andE₂.andE₂.andE₁)

theorem transfer_at (h : Γ ⊢[PRAAx] transfers A B W p q I i j z u)
    (hk : Γ ⊢[PRAAx] lt k I) :
    let l := inst2 (onFiber (screenBit A B) p) k (fiberData zero z u)
    Γ ⊢[PRAAx] rationalEq (weightAt (omitWeights A B W) l j z)
      (weightAt (omitWeights A B W) k i z) := by
  dsimp only
  ipra_rcases eq_or_ne (inst2 A k z) (inst2 B k z) as hit | miss with [h,hk]
  · have off : (inst2 A k z ≐ inst2 B k z) :: Γ ⊢[PRAAx] neg (inst2 (screenBit A B) k z ≐ zero) := by
      rw [bit_at]
      exact .impI (succ_ne_zero ((eqb_of_eq hit.wk).eqSymm.eqTrans Prf.hyp0))
    ipra_rw [onFiber_miss p u off,omitted_weight A B W k j z,omitted_weight A B W k i z]
      using [subst_rationalEq,subst_weightAt]
    exact rationalEq_of_eq ((condVal_one (eqb_of_eq hit)).eqTrans (condVal_one (eqb_of_eq hit)).eqSymm)
  have off : neg (inst2 A k z ≐ inst2 B k z) :: Γ ⊢[PRAAx] inst2 (screenBit A B) k z ≐ zero := by
    rw [bit_at]
    exact eqb_of_ne miss
  ipra_specialize h at k as law with [hk,miss] using [transfers,neg,subst_weightAt,subst_rationalEq,subst_inst2]
  ipra_rw [onFiber_hit p u off,omitted_weight A B W (inst2 p k u) j z,omitted_weight A B W k i z,
    condVal_zero (eqb_of_ne law.andE₂.andE₁),condVal_zero (eqb_of_ne miss)]
    using [subst_rationalEq,subst_weightAt]
  exact law.andE₂.andE₂.andE₂

theorem transfer_total (h : Γ ⊢[PRAAx] transfers A B W p q I i j z u) :
    let V := aggregate (omitWeights A B W)
    Γ ⊢[PRAAx] weightAt V I j z ≐ weightAt V I i z := by
  simp only [aggregate_at]
  refine sum_by_value (permutes_of_forward (failed_fiber h)) ?_
  unfold byValue
  ipra_enter [hk] with [h] using [subst_transfers,subst_rationalEq,subst_inst2,subst_fiberData,subst_pairT]
  exact transfer_at h hk

#print axioms failed_fiber
#print axioms transfer_total

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
