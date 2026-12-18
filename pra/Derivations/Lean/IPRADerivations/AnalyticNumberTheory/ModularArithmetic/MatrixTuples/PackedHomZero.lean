import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameChoices

/-! # Recognizing a trivial space of intertwiners by its cardinality -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d W T V : PTm n}

theorem zero_intertwines (m d W T : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m m d W zero ≐ mul p m d d zero T :=
  (mul_zero _ _ _ _ hp).eqTrans (zero_mul_matrix _ _ _ _ hp).eqSymm

theorem homCount_positive (m d W T : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (homCount p m d W T) :=
  le_congr (.eqRefl _) (homCount_rank _ _ _ _ _).eqSymm (lt_of_le_of_lt (zero_le _)
    (rank_lt_size _ (zero_lt _ _ hp) (homTest_of_mul (zero_intertwines _ _ _ _ hp))))

theorem homCount_nontrivial (hp : Γ ⊢[PRAAx] le one p) (hv : Γ ⊢[PRAAx] lt V (size p m d))
    (e : Γ ⊢[PRAAx] mul p m m d W V ≐ mul p m d d V T) (hn : Γ ⊢[PRAAx] neg (V ≐ zero)) :
    Γ ⊢[PRAAx] lt one (homCount p m d W T) := by
  have a : Γ ⊢[PRAAx] lt zero V := by
    ipra_cases (lt_or_le zero V) as [ok,small] with [hn]
    · exact ok
    exact .botE _ (hn.impE (le_antisymm small (zero_le _)))
  exact lt_congr (.eqRefl _) (homCount_rank _ _ _ _ _).eqSymm
    (lt_of_le_of_lt (lt_of_le_of_lt (zero_le _) (rank_lt_size _ a
      (homTest_of_mul (zero_intertwines _ _ _ _ hp)))) (rank_lt_size _ hv (homTest_of_mul e)))

theorem zero_of_trivial (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] homCount p m d W T ≐ one)
    (hv : Γ ⊢[PRAAx] lt V (size p m d)) (e : Γ ⊢[PRAAx] mul p m m d W V ≐ mul p m d d V T) :
    Γ ⊢[PRAAx] V ≐ zero := by
  ipra_cases (eq_or_ne V zero) as [eq,ne] with [hp,h,hv,e]
  · exact eq
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) h (homCount_nontrivial hp hv e ne))

theorem trivial_of_zero (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift d)) ⟶
      mul (Syn.shift p) (Syn.shift m) (Syn.shift m) (Syn.shift d) (Syn.shift W) (var 0) ≐
      mul (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift d) (var 0) (Syn.shift T) ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] homCount p m d W T ≐ one := by
  unfold homCount
  refine (sum_supported_at _ (zero_lt _ _ hp) ?_).eqTrans
    ((homTest_at _ _ _ _ _ _).eqTrans (eqb_of_eq (zero_intertwines _ _ _ _ hp)))
  ipra_enter [hv,ne] using [subst_size,subst_homData]
  refine (homTest_at _ _ _ _ _ _).eqTrans (eqb_of_ne ?_)
  exact .impI (ne.wk.impE ((h.allOpen.wk.wk.wk.impE hv.wk).impE .hyp0).eqSymm)

theorem homCount_self (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] lt T (size p d d)) :
    Γ ⊢[PRAAx] lt one (homCount p d d T T) :=
  homCount_nontrivial (le_trans Common.one_le_two hp) (unit_lt _ (le_trans Common.one_le_two hp))
    ((mul_unit hp ht).eqTrans (unit_mul hp ht).eqSymm) (unit_ne_zero hp hd)

#print axioms trivial_of_zero
#print axioms homCount_self

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
