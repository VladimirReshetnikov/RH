import IPRADerivations.Foundations.FilteredParameters
import IPRADerivations.Foundations.FilteredPartition

/-! # A retraction between equally large filtered sets is reversible

Mark the target rows on which decoding gives a retained source row
and encoding returns the original row. Every image is marked, so the
count of unmarked target rows is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K L P F G : PTm 2} {N M x y u v i j z : PTm n}

theorem kept_of_full_image
    (h : Γ ⊢[PRAAx] retractsVia K (keepNonzero L P) F G N M x (pairT y z) u v)
    (e : Γ ⊢[PRAAx] rank K N x ≐ rank L M y)
    (hj : Γ ⊢[PRAAx] lt j M) (a : Γ ⊢[PRAAx] neg (inst2 L j y ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 P j z ≐ zero) := by
  ipra_enter [miss] with [h,e,hj,a]
  have b := le_congr (e.eqTrans (rank_partition L P M y z)) (.eqRefl _) (rank_le_via h)
  have c := lt_of_le_of_lt (zero_le _) (rank_lt_size _ hj (keepZero_of a miss))
  have d := add_le_add_right (rank (keepNonzero L P) M (pairT y z)) c
  exact lt_irrefl _ _ (le_trans (le_congr ((succ_add _ _).eqTrans (congrSucc (zero_add _))) (.eqRefl _) d) b)

private def returns (K F G : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let i := inst2 G (var 0) (sndT b)
  eqb (monus (succ i) (fstT a)) zero * (inst2 K i (sndT a) * eqb (inst2 F i (fstT b)) (var 0))

private theorem returns_at (K F G : PTm 2) (N x u v j : PTm n) :
    let i := inst2 G j v
    Γ ⊢[PRAAx] inst2 (returns K F G) j (pairT (pairT N x) (pairT u v)) ≐
      eqb (monus (succ i) N) zero * (inst2 K i x * eqb (inst2 F i u) j) := by
  dsimp only
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT (pairT N x) (pairT u v)] (returns K F G) ≐ _
  simp only [returns,subst_inst2,subst_eqb,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,PTm.subst_mul]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inst2,subst_eqb]

private theorem returns_of (h : Γ ⊢[PRAAx] inst2 G (inst2 F i u) v ≐ i)
    (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (returns K F G) (inst2 F i u) (pairT (pairT N x) (pairT u v)) ≐ zero) := by
  ipra_rw [returns_at,h,eqb_of_eq hi,eqb_of_eq (.eqRefl _),one_mul,Common.mul_one_right]
    using [subst_inst2,subst_eqb]
  exact a

theorem reverse_via (h : Γ ⊢[PRAAx] retractsVia K L F G N M x y u v)
    (e : Γ ⊢[PRAAx] rank K N x ≐ rank L M y) :
    Γ ⊢[PRAAx] retractsVia L K G F M N y x v u := by
  have r : Γ ⊢[PRAAx] retractsVia K (keepNonzero L (returns K F G)) F G N M x
      (pairT y (pairT (pairT N x) (pairT u v))) u v := by
    unfold retractsVia
    ipra_enter [hi,a] with [h] using [subst_retractsVia]
    have b := retractsVia_at h hi a
    exact .andI b.andE₁ (.andI (keepNonzero_of b.andE₂.andE₁ (returns_of b.andE₂.andE₂ hi a)) b.andE₂.andE₂)
  unfold retractsVia
  ipra_enter [hj,a] with [e,r] using [subst_retractsVia,rank]
  have ok := kept_of_full_image r e hj a
  ipra_rw [returns_at] at ok using [subst_inst2,subst_eqb]
  exact .andI (eq_of_eqb_ne (.impI (ok.wk.impE (mul_eq_zero_of_left .hyp0))))
    (.andI (.impI (ok.wk.impE (mul_eq_zero_of_right (mul_eq_zero_of_left .hyp0))))
      (eq_of_eqb_ne (.impI (ok.wk.impE (mul_eq_zero_of_right (mul_eq_zero_of_right .hyp0))))))

#print axioms reverse_via

end LeanProofs.IPRA.Foundations.FilteredEnumeration
