import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Core.InductTactics

/-! # Rank and selection for a test retaining an entire interval -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {K : PTm 2} {N x i : PTm n}

def keepsAll (K : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero))

ipra_subst keepsAll [Syn.subst_shift,Syn.shift_subst]

theorem keepsAll_at (h : Γ ⊢[PRAAx] keepsAll K N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero) := by
  ipra_elim h at i with [hi] using [keepsAll,subst_inst2]

theorem rank_of_all (h : Γ ⊢[PRAAx] keepsAll K N x) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] rank K i x ≐ i := by
  ipra_induct_upto i using [rank,subst_ap2]
  · exact rank_zero _ _
  · ipra_step [ih,hj] with [h,hi] using [rank,subst_ap2,subst_keepsAll]
    have test := keepsAll_at h (lt_of_lt_of_le hj hi)
    exact (rank_succ _ _ _).eqTrans
      ((congrAdd ih (sg_of_ne test)).eqTrans (succ_eq_add_one _).eqSymm)

theorem sel_of_all (h : Γ ⊢[PRAAx] keepsAll K N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sel K i N x ≐ i := by
  have e := sel_spec K (lt_congr (.eqRefl _) (rank_of_all h (le_refl _)).eqSymm hi)
  exact (rank_of_all h (le_of_lt e.andE₁)).eqSymm.eqTrans e.andE₂.andE₂

#print axioms rank_of_all
#print axioms sel_of_all

end LeanProofs.IPRA.Foundations.FilteredEnumeration
