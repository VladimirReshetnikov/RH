import IPRADerivations.Combinatorics.OccupancyDegree
import IPRADerivations.Foundations.BlockedSum

/-! # Transposing a diagram inside a rectangle

The transpose counts rows extending beyond each column. For nonincreasing
row lengths, a box at (i,c) survives the transpose exactly at (c,i).
Transposing twice recovers the row lengths throughout the rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (ltBit subst_ltBit lt_bit_zero_of_le lt_bit_one_iff lt_bit_le_one)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N W i j x y : PTm n} {f g : PTm 2}

def earlier (f : PTm 2) (j x : PTm n) := Fm.all
  (le (var 0) (Syn.shift j) ⟶
    le (inst2 f (Syn.shift j) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x)))

def decreasing (f : PTm 2) (N x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ earlier f (var 0) (Syn.shift x))

ipra_subst earlier
ipra_subst decreasing

theorem decreasing_at (h : Γ ⊢[PRAAx] decreasing f N x) (hj : Γ ⊢[PRAAx] lt j N)
    (hij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (inst2 f j x) (inst2 f i x) := by
  ipra_elim h at j with [hj] using [decreasing,subst_earlier] at i with [hij] using [earlier,subst_inst2]

def transpose (f : PTm 2) := oB (initial f)

private theorem bit_at (f : PTm 2) (c i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (initial f)) i (pairT c x) ≐ ltBit c (inst2 f i x) :=
  (Fubini.row_pt _ _ _ _).eqTrans (initial_lt_bit _ _ _ _)

private theorem rows_le (f : PTm 2) (c x N : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (rowB (initial f))) N (pairT c x)) N := by
  refine le_congr (.eqRefl _) (Common.mul_one_right N) (sum_le_uniform_bound _ ?_)
  ipra_enter [_hi] using [one]
  exact le_congr (bit_at _ _ _ _).eqSymm (.eqRefl _) (lt_bit_le_one _ _)

theorem transpose_le (f : PTm 2) (c N x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (transpose f) c (pairT N x)) N :=
  le_congr (oB_at _ _ _ _).eqSymm (.eqRefl _) (rows_le _ _ _ _)

theorem transpose_congr (c : PTm n) (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] inst2 (transpose f) c (pairT N x) ≐ inst2 (transpose g) c (pairT N y) := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hi]
  ipra_rw [bit_at,bit_at,h.allOpen.wk.impE hi] using [subst_ltBit]

theorem transpose_bit (c : PTm n) (h : Γ ⊢[PRAAx] decreasing f N x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ltBit i (inst2 (transpose f) c (pairT N x)) ≐ ltBit c (inst2 f i x) := by
  unfold transpose
  ipra_rw [oB_at] using [subst_ltBit]
  ipra_cases lt_or_le c (inst2 f i x) as [inside,outside] with [h,hi]
  · refine ((lt_bit_one_iff _ _).iffMpr ?_).eqTrans ((lt_bit_one_iff _ _).iffMpr inside).eqSymm
    refine le_trans (le_sum_of_one_le _ ?_) (prefix_le _ _ hi)
    ipra_enter [hj] with [h,hi,inside] using [subst_decreasing,subst_inst2]
    have hit := lt_of_lt_of_le inside (decreasing_at h hi (Common.le_of_lt_succ hj))
    exact le_congr (.eqRefl _) ((bit_at _ _ _ _).eqTrans
      ((lt_bit_one_iff _ _).iffMpr hit)).eqSymm (le_refl _)
  · refine (lt_bit_zero_of_le ?_).eqTrans (lt_bit_zero_of_le outside).eqSymm
    refine le_congr (sum_trim _ _ _ _ (le_of_lt hi) ?_).eqSymm (.eqRefl _) (rows_le _ _ _ _)
    ipra_enter [hj,hij] with [h,outside] using [subst_decreasing,subst_inst2]
    exact (bit_at _ _ _ _).eqTrans (lt_bit_zero_of_le (le_trans (decreasing_at h hj hij) outside))

theorem transpose_twice (h : Γ ⊢[PRAAx] decreasing f N x)
    (hi : Γ ⊢[PRAAx] lt i N) (width : Γ ⊢[PRAAx] le (inst2 f i x) W) :
    Γ ⊢[PRAAx] inst2 (transpose (transpose f)) i (pairT W (pairT N x)) ≐ inst2 f i x := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((pB_at _ _ _ _).eqSymm.eqTrans (initial_column width)))
  apply sum_congr_bounded
  ipra_enter [_hc] with [h,hi] using [subst_decreasing]
  exact (bit_at _ _ _ _).eqTrans ((transpose_bit _ h hi).eqTrans
    ((Fubini.col_pt _ _ _ _).eqTrans (initial_lt_bit _ _ _ _)).eqSymm)

#print axioms subst_earlier
#print axioms subst_decreasing
#print axioms decreasing_at
#print axioms transpose_le
#print axioms transpose_congr
#print axioms transpose_bit
#print axioms transpose_twice

end LeanProofs.IPRA.Combinatorics.Occupancy
