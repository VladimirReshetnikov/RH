import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowWords
import IPRADerivations.Algebra.PolynomialWords.DivUnique

/-! # Lower unitriangular matrices are invertible over any residue ring

A nonzero row times such a matrix retains its last nonzero coordinate.
The zero-target Sylvester solver then constructs an inverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (topGap wdeg deg_lt deg_top deg_above_wdeg word_zero_of_gap coef_zero_word)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d T A i j : PTm n}

def lowerColumn (p d T j : PTm n) :=
  Fm.all (le (var 0) (Syn.shift j) ⟶
    entry (Syn.shift p) (Syn.shift d) (Syn.shift T) (var 0) (Syn.shift j) ≐ eqb (Syn.shift j) (var 0))

def unitLower (p d T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ lowerColumn (Syn.shift p) (Syn.shift d) (Syn.shift T) (var 0))

ipra_subst lowerColumn [Syn.shift_subst,Syn.subst_shift,subst_entry]
ipra_subst unitLower [Syn.shift_subst,Syn.subst_shift,subst_lowerColumn]

theorem unitLower_at (h : Γ ⊢[PRAAx] unitLower p d T)
    (leij : Γ ⊢[PRAAx] le i j) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d T i j ≐ eqb j i := by
  have a : Γ ⊢[PRAAx] lowerColumn p d T j := by
    ipra_elim h at j with [hj] using [unitLower,subst_lowerColumn]
  ipra_elim a at i with [leij] using [lowerColumn,subst_entry]

theorem lower_pivot (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] unitLower p d T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d)
    (last : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶ lt (Syn.shift j) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift m) (Syn.shift A) (Syn.shift i) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] entry p m (mul p m d d A T) i j ≐ entry p m A i j := by
  refine (mul_at _ _ _ hp hi hj).eqTrans (Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _))
    (rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)))
  refine (sum_supported_at _ hj ?_).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans ?_)
  · ipra_enter [hk,ne] with [h,hj] using [subst_args,subst_unitLower]
    refine (factor_at _ _ _ _ _ _ _ _).eqTrans ?_
    have a := last.allOpen.wk2.impE hk
    ipra_cases (lt_or_le (Syn.shift j) (var 0)) as [large,small] with [a,h,hj,ne]
    · exact mul_eq_zero_of_left (a.impE large)
    exact mul_eq_zero_of_right ((unitLower_at h small hj).eqTrans (eqb_of_ne ne))
  exact (congrMul (.eqRefl _) ((unitLower_at h (le_refl _) hj).eqTrans
    (eqb_of_eq (.eqRefl _)))).eqTrans (Common.mul_one_right _)

theorem lower_row_zero (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] unitLower p d T)
    (hi : Γ ⊢[PRAAx] lt i m) (e : Γ ⊢[PRAAx] mul p m d d A T ≐ zero) :
    Γ ⊢[PRAAx] row p m d A i ≐ zero := by
  let a := row p m d A i
  ipra_cases (lt_or_le (topGap p a d) d) as [small,big] with [hp,h,hi,e]
  · have hj := deg_lt small
    have z := row_digit A hp hi hj
    refine .botE _ ((deg_top small).impE (z.eqTrans ?_))
    refine (lower_pivot hp h hi hj ?_).eqSymm.eqTrans ?_
    · ipra_enter [hk,above] with [hp,hi,small] using [a,subst_row,subst_entry,topGap,wdeg,Search.mu]
      exact (row_digit _ hp hi hk).eqSymm.eqTrans (deg_above_wdeg small above hk)
    ipra_rw [e] using [subst_entry]
    exact coef_zero_word hp _
  exact word_zero_of_gap hp (row_lt _ _ _ _ hp) big

theorem unitLower_frame (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] unitLower p d T) :
    Γ ⊢[PRAAx] frameTest p d d T ≐ one := by
  refine frame_of_trivial_target hp (trivial_of_zero hp ?_)
  ipra_enter [ha,e] with [hp,h] using [subst_mul,subst_size,subst_unitLower]
  have a := e.eqSymm.eqTrans (zero_mul_matrix _ _ _ _ hp)
  refine ext_rows hp ha (zero_lt _ _ hp) ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,h,a] using [subst_row,subst_unitLower,subst_mul]
  exact (lower_row_zero hp h hi a).eqTrans (row_zero _ hp hi).eqSymm

#print axioms lower_pivot
#print axioms unitLower_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
