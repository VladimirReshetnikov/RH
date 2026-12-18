import IPRADerivations.Foundations.FilteredRankTransport
import IPRADerivations.Core.InductTactics

/-! # Composing two scans of a filtered list

If K retains only elements of H, one may first enumerate H and
then apply a test L to the resulting positions. Only the values
of L at actual positions are constrained. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Foundations

open_ipra exports
open LeanProofs.IPRA.Signum (sg)

theorem BoundedReflection.exB_one (f : PTm 2) {n : ℕ} {Γ : List (Fm PTm n)} (x : PTm n) :
    Γ ⊢[PRAAx] sg (exB f one x) ≐ sg (inst2 f zero x) := by
  ipra_cases (ex_cases f one x) as [z,o]
  · exact (sg_of_zero z).eqTrans (sg_of_zero (ex_none f z (le_refl one))).eqSymm
  · ipra_obtain ⟨lt,nz⟩ := ex_elim f o
    have e := le_antisymm (Order.le_of_lt_succ lt) (zero_le _)
    exact (sg_of_ne (.impI (one_ne_zero _ (o.wk.eqSymm.eqTrans .hyp0)))).eqTrans
      (sg_of_ne (Order.ne_zero_congr (congrInst2 f e (.eqRefl _)) nz)).eqSymm

namespace FilteredEnumeration

variable {n : ℕ} {Γ : List (Fm PTm n)} {H K L : PTm 2} {x y z N i : PTm n}

def retests (H K L : PTm 2) (x y z N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 H (var 0) (Syn.shift x) ≐ zero) ⟶
    sg (inst2 L (rank H (var 0) (Syn.shift x)) (Syn.shift z)) ≐
      sg (inst2 K (var 0) (Syn.shift y)))

ipra_subst retests [Syn.subst_shift,Syn.shift_subst,sg,rank,subst_ap2]

theorem retests_at (h : Γ ⊢[PRAAx] retests H K L x y z N) (hi : Γ ⊢[PRAAx] lt i N)
    (a : Γ ⊢[PRAAx] neg (inst2 H i x ≐ zero)) :
    Γ ⊢[PRAAx] sg (inst2 L (rank H i x) z) ≐ sg (inst2 K i y) := by
  ipra_elim h at i with [hi,a] using [retests,sg,subst_inst2,rank,subst_ap2]

theorem rank_compose (h : Γ ⊢[PRAAx] included K H y x N)
    (t : Γ ⊢[PRAAx] retests H K L x y z N) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] rank L (rank H i x) z ≐ rank K i y := by
  ipra_induct_upto i using [rank,subst_ap2]
  · exact (congrAp2 _ (rank_zero _ _) (.eqRefl _)).eqTrans
      ((rank_zero _ _).eqTrans (rank_zero _ _).eqSymm)
  · ipra_step [ih,hj] with [h,t,hi] using [rank,subst_ap2,subst_included,subst_retests]
    ipra_scope j sh Δ shifting [x,y]
    have small := lt_of_lt_of_le hj hi
    refine Prf.eqTrans ?_ (rank_succ _ _ _).eqSymm
    ipra_cases (eq_or_ne (inst2 H j x') zero) as [zH,kH] with [h,t,ih,small]
    · have zK : ((inst2 H j x' ≐ zero) :: Δ) ⊢[PRAAx] inst2 K j y' ≐ zero := by
        ipra_cases (eq_or_ne (inst2 K j y') zero) as [miss,hit] with [h,small,zH]
        · exact miss
        · exact .botE _ ((included_at h small hit).impE zH)
      have e := (rank_succ _ _ _).eqTrans
        ((congrAdd (.eqRefl _) (sg_of_zero zH)).eqTrans (add_zero _))
      exact (congrAp2 _ e (.eqRefl _)).eqTrans (ih.eqTrans
        ((congrAdd (.eqRefl _) (sg_of_zero zK)).eqTrans (add_zero _)).eqSymm)
    · have e := (rank_succ _ _ _).eqTrans
        ((congrAdd (.eqRefl _) (sg_of_ne kH)).eqTrans (succ_eq_add_one _).eqSymm)
      exact (congrAp2 _ e (.eqRefl _)).eqTrans ((rank_succ _ _ _).eqTrans
        (congrAdd ih (retests_at t small kH)))

theorem sel_compose (h : Γ ⊢[PRAAx] included K H y x N)
    (t : Γ ⊢[PRAAx] retests H K L x y z N) (hi : Γ ⊢[PRAAx] lt i (rank K N y)) :
    Γ ⊢[PRAAx] sel H (sel L i (rank H N x) z) N x ≐ sel K i N y := by
  ipra_obtain ⟨bound,active,eq⟩ := sel_spec K hi
  have kept := included_at h bound active
  have row := (retests_at t bound kept).eqTrans (sg_of_ne active)
  have hit : Γ ⊢[PRAAx] neg (inst2 L (rank H (sel K i N y) x) z ≐ zero) :=
    .impI (BoundedReflection.one_ne_zero _ (row.wk.eqSymm.eqTrans (sg_of_zero .hyp0)))
  have pos := (rank_compose h t (le_of_lt bound)).eqTrans eq
  have loc := sel_rank L (rank_lt_size H bound kept) hit
  ipra_rw [pos] at loc using [sel,BoundedReflection.wit]
  ipra_rw [loc] using [sel,BoundedReflection.wit]
  exact sel_rank H bound kept

#print axioms rank_compose
#print axioms sel_compose

end FilteredEnumeration
end LeanProofs.IPRA.Foundations
