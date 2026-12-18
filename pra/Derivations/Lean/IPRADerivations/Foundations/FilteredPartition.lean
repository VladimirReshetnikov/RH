import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics

/-! # Partitioning a filtered count by a second test -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K F : PTm 2} {i x y : PTm n}

def keepZero (K F : PTm 2) : PTm 2 :=
  inst2 K (var 0) (fstT (var 1)) * eqb (inst2 F (var 0) (sndT (var 1))) zero

def keepNonzero (K F : PTm 2) : PTm 2 :=
  inst2 K (var 0) (fstT (var 1)) * inst2 (sgB F) (var 0) (sndT (var 1))

theorem keepZero_at (K F : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (keepZero K F) i (pairT x y) ≐ inst2 K i x * eqb (inst2 F i y) zero := by
  ipra_eval [keepZero,subst_eqb,subst_inst2]
  exact congrMul (congrInst2 K (.eqRefl _) (fst_pair _ _))
    (Common.congrEqb (congrInst2 F (.eqRefl _) (snd_pair _ _)) (.eqRefl _))

theorem keepNonzero_at (K F : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (keepNonzero K F) i (pairT x y) ≐ inst2 K i x * sg (inst2 F i y) := by
  ipra_eval [keepNonzero,subst_inst2]
  exact congrMul (congrInst2 K (.eqRefl _) (fst_pair _ _))
    (Common.congrSg (congrInst2 F (.eqRefl _) (snd_pair _ _)))

theorem partition_zero (K : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] inst2 F i y ≐ zero) :
    Γ ⊢[PRAAx] (inst2 (keepZero K F) i (pairT x y) ≐ inst2 K i x) ⋏
      inst2 (keepNonzero K F) i (pairT x y) ≐ zero :=
  .andI ((keepZero_at _ _ _ _ _).eqTrans
    ((congrMul (.eqRefl _) (eqb_of_eq h)).eqTrans (Common.mul_one_right _)))
    ((keepNonzero_at _ _ _ _ _).eqTrans (mul_eq_zero_of_right ((Common.congrSg h).eqTrans sg_zero)))

theorem partition_ne (K : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] neg (inst2 F i y ≐ zero)) :
    Γ ⊢[PRAAx] (inst2 (keepZero K F) i (pairT x y) ≐ zero) ⋏
      inst2 (keepNonzero K F) i (pairT x y) ≐ inst2 K i x :=
  .andI ((keepZero_at _ _ _ _ _).eqTrans (mul_eq_zero_of_right (eqb_of_ne h)))
    ((keepNonzero_at _ _ _ _ _).eqTrans
      ((congrMul (.eqRefl _) (sg_of_ne h)).eqTrans (Common.mul_one_right _)))

theorem keepZero_of (hk : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) (hf : Γ ⊢[PRAAx] inst2 F i y ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 (keepZero K F) i (pairT x y) ≐ zero) :=
  .impI (hk.wk.impE ((partition_zero _ _ hf.wk).andE₁.eqSymm.eqTrans .hyp0))

theorem keepNonzero_of (hk : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hf : Γ ⊢[PRAAx] neg (inst2 F i y ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (keepNonzero K F) i (pairT x y) ≐ zero) :=
  .impI (hk.wk.impE ((partition_ne _ _ hf.wk).andE₂.eqSymm.eqTrans .hyp0))

theorem of_keepZero (h : Γ ⊢[PRAAx] neg (inst2 (keepZero K F) i (pairT x y) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero) ⋏ (inst2 F i y ≐ zero) := by
  ipra_cases (eq_or_ne (inst2 F i y) zero) as [eq,ne] with [h]
  · exact .andI (.impI (h.wk.impE ((partition_zero _ _ eq.wk).andE₁.eqTrans .hyp0))) eq
  exact .botE _ (h.impE (partition_ne _ _ ne).andE₁)

theorem of_keepNonzero (h : Γ ⊢[PRAAx] neg (inst2 (keepNonzero K F) i (pairT x y) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero) ⋏ neg (inst2 F i y ≐ zero) := by
  ipra_cases (eq_or_ne (inst2 F i y) zero) as [eq,ne] with [h]
  · exact .botE _ (h.impE (partition_zero _ _ eq).andE₂)
  exact .andI (.impI (h.wk.impE ((partition_ne _ _ ne.wk).andE₂.eqTrans .hyp0))) ne

theorem rank_partition (K F : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] rank K N x ≐ rank (keepZero K F) N (pairT x y) + rank (keepNonzero K F) N (pairT x y) := by
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) (sum_add _ _ _ _)
  ipra_enter [_hi]
  rw [inst2_addBody,inst2_sgB,inst2_sgB,inst2_sgB]
  ipra_scope i sh Δ shifting [x,y]
  ipra_cases (eq_or_ne (inst2 F i y') zero) as [eq,ne]
  · have a := partition_zero K x' eq
    exact ((congrAdd (Common.congrSg a.andE₁) ((Common.congrSg a.andE₂).eqTrans sg_zero)).eqTrans
      (add_zero _)).eqSymm
  have a := partition_ne K x' ne
  exact ((congrAdd ((Common.congrSg a.andE₁).eqTrans sg_zero) (Common.congrSg a.andE₂)).eqTrans
    (zero_add _)).eqSymm

#print axioms rank_partition

end LeanProofs.IPRA.Foundations.FilteredEnumeration
