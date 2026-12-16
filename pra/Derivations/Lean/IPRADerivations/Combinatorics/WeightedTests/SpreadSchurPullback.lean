import IPRADerivations.Combinatorics.WeightedTests.SpreadPartialPartition
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Foundations.BoundedReflection

/-! # Finite change of variables on the support of a weight

Only strictly positive source terms need an in-range image. Two such
terms cannot share an image, so each target fiber costs at most the
weight at that target. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases ex_elim ex_none)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B T : PTm 2} {L K x y t i j k : PTm n}

def uniqueAt (A T : PTm 2) (L x t i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ le one (inst2 A (var 0) (Syn.shift x)) ⟶
    inst2 T (Syn.shift i) (Syn.shift t) ≐ inst2 T (var 0) (Syn.shift t) ⟶ Syn.shift i ≐ var 0)

def pullback (A B T : PTm 2) (L K x y t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ le one (inst2 A (var 0) (Syn.shift x)) ⟶
    let u := inst2 T (var 0) (Syn.shift t)
    lt u (Syn.shift K) ⋏ le (inst2 A (var 0) (Syn.shift x)) (inst2 B u (Syn.shift y)) ⋏
      uniqueAt A T (Syn.shift L) (Syn.shift x) (Syn.shift t) (var 0))

ipra_subst uniqueAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst pullback [Syn.subst_shift,Syn.shift_subst,subst_uniqueAt]

theorem pullback_at (h : Γ ⊢[PRAAx] pullback A B T L K x y t)
    (hi : Γ ⊢[PRAAx] lt i L) (pos : Γ ⊢[PRAAx] le one (inst2 A i x)) :
    Γ ⊢[PRAAx] lt (inst2 T i t) K ⋏ le (inst2 A i x) (inst2 B (inst2 T i t) y) ⋏
      uniqueAt A T L x t i := by
  ipra_elim h at i with [hi,pos] using [pullback,subst_inst2,subst_uniqueAt]

theorem unique_at (h : Γ ⊢[PRAAx] uniqueAt A T L x t i)
    (hj : Γ ⊢[PRAAx] lt j L) (pos : Γ ⊢[PRAAx] le one (inst2 A j x))
    (eq : Γ ⊢[PRAAx] inst2 T i t ≐ inst2 T j t) : Γ ⊢[PRAAx] i ≐ j := by
  ipra_elim h at j with [hj,pos,eq] using [uniqueAt,subst_inst2]

private theorem miss (h : Γ ⊢[PRAAx] uniqueAt A T L x t i)
    (eq : Γ ⊢[PRAAx] inst2 T i t ≐ k) (hj : Γ ⊢[PRAAx] lt j L)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] inst2 (cell T A) j (pairT k (pairT t x)) ≐ zero := by
  ipra_rw [cell_at]
  ipra_rcases eq_or_ne (inst2 A j x) zero as z | nz with [h,eq,hj,ne]
  · ipra_rw [z,mul_zero]
  · apply mul_eq_zero_of_left
    refine eqb_of_ne (.impI ?_)
    exact ne.wk.impE (unique_at h.wk hj.wk (OrderTactics.one_le_of_ne_zero nz.wk)
      (eq.wk.eqTrans Prf.hyp0.eqSymm))

theorem unique_mass (h : Γ ⊢[PRAAx] uniqueAt A T L x t i)
    (hi : Γ ⊢[PRAAx] lt i L) (eq : Γ ⊢[PRAAx] inst2 T i t ≐ k) :
    Γ ⊢[PRAAx] mass T A L k t x ≐ inst2 A i x := by
  refine (sum_supported_at _ hi ?_).eqTrans (cell_of_member A x eq)
  ipra_enter [hj,ne] with [h,eq] using [subst_uniqueAt,subst_inst2]
  exact miss h eq hj ne

private theorem live (ne : Γ ⊢[PRAAx] neg (inst2 (cell T A) i (pairT k (pairT t x)) ≐ zero)) :
    Γ ⊢[PRAAx] inst2 T i t ≐ k ⋏ le one (inst2 A i x) := by
  ipra_rcases eq_or_ne (inst2 T i t) k as eq | diff with [ne]
  · refine .andI eq (OrderTactics.one_le_of_ne_zero (.impI ?_))
    exact ne.wk.impE ((cell_of_member A x eq.wk).eqTrans Prf.hyp0)
  · exact .botE _ (ne.impE ((cell_at _ _ _ _ _ _).eqTrans (mul_eq_zero_of_left (eqb_of_ne diff))))

theorem pullback_mass (k : PTm n) (h : Γ ⊢[PRAAx] pullback A B T L K x y t) :
    Γ ⊢[PRAAx] le (mass T A L k t x) (inst2 B k y) := by
  let w := pairT k (pairT t x)
  ipra_rcases ex_cases (cell T A) L w as empty | hit with [h]
  · refine le_congr (sum_zero_of_bounded _ w L ?_).eqSymm (.eqRefl _) (zero_le _)
    ipra_enter [hi] with [empty]
    exact ex_none (f := cell T A) empty hi
  · have src := ex_elim (f := cell T A) hit
    have pos := live src.andE₂
    have data := pullback_at h src.andE₁ pos.andE₂
    exact le_congr (unique_mass data.andE₂.andE₂ src.andE₁ pos.andE₁).eqSymm
      (congrInst2 B pos.andE₁ (.eqRefl _)) data.andE₂.andE₁

theorem pullback_sum (h : Γ ⊢[PRAAx] pullback A B T L K x y t) :
    Γ ⊢[PRAAx] le (ap2 (sumF A) L x) (ap2 (sumF B) K y) := by
  refine le_trans ?_ (le_congr (fubini (incidence T A) L K (pairT t x)).eqSymm (.eqRefl _) ?_)
  · ipra_sum_lin on L [hi] with [h] using [subst_pullback]
    ipra_rcases eq_or_ne (inst2 A (var 0) (Syn.shift x)) zero as z | nz with [h,hi]
    · exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
    · have range := (pullback_at h hi (OrderTactics.one_le_of_ne_zero nz)).andE₁
      exact le_congr (.eqRefl _) (row_at _ _ _ _ _ _ range).eqSymm (le_refl _)
  · ipra_sum_lin on K [_hk] with [h] using [subst_pullback]
    ipra_rw [body_at]
    exact pullback_mass _ h

#print axioms unique_mass
#print axioms pullback_sum

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
