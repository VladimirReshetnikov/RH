import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceConstraints
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedLinear

/-! # Integral spanning of arrays with zero coordinate sums

Iterate the prefix construction from the last axis to the first.
A reverse induction verifies the line constraints at every level.
A forward induction then reconstructs the given array from the
computed integral coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedArray (unpack transform subst_transform)
open SpreadRamifiedTensor (params start stage rows width advance tensor incoming outgoing
  subst_width subst_stage subst_rows combination data expand_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def contract : PTm 3 :=
  let p : PTm 3 := var 2
  let z := fstT (sndT p)
  let f := fstT (sndT (sndT p))
  peel (rows (fstT p) z f (monus f (succ (var 0)))) z (var 1)

def retreat (c z f y t : PTm n) := ap2 (rec2 start contract) t (params c z f y)
def atStage (c z f y k : PTm n) := retreat c z f y (monus f k)
def recover (c z f y : PTm n) := atStage c z f y zero

ipra_subst retreat [params]
ipra_subst atStage
ipra_subst recover

theorem retreat_zero (c z f y : PTm n) :
    Γ ⊢[PRAAx] retreat c z f y zero ≐ y := by
  ipra_eval [retreat,start,params]

theorem retreat_succ (c z f y t : PTm n) :
    Γ ⊢[PRAAx] retreat c z f y (succ t) ≐
      peel (rows c z f (monus f (succ t))) z (retreat c z f y t) := by
  ipra_eval [retreat,contract,params,subst_peel,subst_rows]

theorem atStage_step (c z f y k : PTm n) (hk : Γ ⊢[PRAAx] lt k f) :
    Γ ⊢[PRAAx] atStage c z f y k ≐ peel (rows c z f k) z (atStage c z f y (succ k)) := by
  unfold atStage
  have e : Γ ⊢[PRAAx] monus f (succ (monus f (succ k))) ≐ k := by
    ipra_rw [← Common.monus_succ_of_lt hk,Common.monus_monus_of_le (le_of_lt hk)]
  ipra_rw [Common.monus_succ_of_lt hk,retreat_succ,e] using [subst_retreat,subst_peel,subst_rows]

theorem retreat_valid (c z f y t : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] constraints c z f f y) (ht : Γ ⊢[PRAAx] le t f) :
    Γ ⊢[PRAAx] constraints c z f (monus f t) (retreat c z f y t) := by
  ipra_binduct_upto t using [subst_constraints,subst_retreat]
  · ipra_rw [monus_zero,retreat_zero] using [subst_constraints]
    exact h
  · ipra_step [ih,hi] with [hc,hz,ht] using [subst_constraints,subst_retreat]
    have lt := lt_of_lt_of_le hi ht
    ipra_rw [Common.monus_succ_of_lt lt] at ih using [subst_constraints]
    ipra_rw [retreat_succ] using [subst_constraints]
    exact peel_constraints _ _ _ _ _ hc hz (Common.monus_succ_lt _ _ lt) ih

theorem atStage_valid (c z f y k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] constraints c z f f y) (hk : Γ ⊢[PRAAx] le k f) :
    Γ ⊢[PRAAx] constraints c z f k (atStage c z f y k) := by
  have result := retreat_valid c z f y (monus f k) hc hz h (Common.monus_le_self _ _)
  ipra_rw [Common.monus_monus_of_le hk] at result using [subst_constraints]
  exact result

theorem reconstruct_step (c z f y k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] constraints c z f f y) (hk : Γ ⊢[PRAAx] lt k f)
    (ih : Γ ⊢[PRAAx] same (width c z f k) (stage c z f (recover c z f y) k) (atStage c z f y k)) :
    Γ ⊢[PRAAx] same (width c z f (succ k)) (stage c z f (recover c z f y) (succ k))
      (atStage c z f y (succ k)) := by
  have size : Γ ⊢[PRAAx] le one (rows c z f k) := by ipra_pos with [hc,hz] using [rows]
  have ok := atStage_valid c z f y (succ k) hc hz h hk
  ipra_rw [incoming _ _ _ _ hk,atStage_step _ _ _ _ _ hk] at ih using [subst_same]
  ipra_rw [outgoing,advance] using [subst_same]
  exact same_trans (same_transform _ _ _ _ size ih)
    (restore_rows _ _ _ size hz (outermost _ _ _ _ _ ok))

theorem reconstruct_upto (c z f y t : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] constraints c z f f y) (ht : Γ ⊢[PRAAx] le t f) :
    Γ ⊢[PRAAx] same (width c z f t) (stage c z f (recover c z f y) t)
      (atStage c z f y t) := by
  ipra_binduct_upto t using [subst_same,subst_width,subst_stage,subst_atStage,subst_recover]
  · ipra_rw [SpreadRamifiedTensor.initial] using [subst_same]
    exact same_refl _ _
  · ipra_step [ih,hi] with [hc,hz,h,ht] using
      [subst_constraints,subst_same,subst_width,subst_stage,subst_atStage,subst_recover]
    exact reconstruct_step _ _ _ _ _ hc hz h (lt_of_lt_of_le hi ht) ih

theorem reconstruct (c z f y : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] constraints c z f f y) :
    Γ ⊢[PRAAx] same (c*pw (succ z) f) (tensor c z f (recover c z f y)) y := by
  have recov := reconstruct_upto c z f y f hc hz h (le_refl _)
  have endAt : Γ ⊢[PRAAx] atStage c z f y f ≐ y := by
    unfold atStage
    ipra_rw [monus_self,retreat_zero] using [subst_retreat]
  have size : Γ ⊢[PRAAx] width c z f f ≐ c*pw (succ z) f := by
    unfold width
    ipra_rw [monus_self,pw_zero,Common.mul_one_right]
  ipra_rw [size,endAt] at recov using [subst_same]
  exact recov

theorem integral_span (c z f y i : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] constraints c z f f y) (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f)) :
    Γ ⊢[PRAAx] ZT.eq (combination.sum (c*pw z f) (data c z f i (recover c z f y)))
      (unpack.val i y) :=
  ZT.derive ((expand_at c z f i _ hc hz hi).trans (ZT.toZ_eq (same_at (reconstruct c z f y hc hz h) hi)))

#print axioms reconstruct
#print axioms integral_span

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
