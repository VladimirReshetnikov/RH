import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTupleValid
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCellsExt

/-! # Principal intervals in residue matrix tuples

Read a contiguous principal square, or insert a smaller tuple on
that square and use the identity elsewhere. Neither construction
requires invertibility. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov (word read_word subst_word args subst_args cut cut_before cut_after subst_cut)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f k a i j l A : PTm n}

def tupleColumn (T : PTm 3) : PTm 2 :=
  word (inst3 T (var 0) (fstT (var 1)) (sndT (var 1))) (fstT (fstT (var 1)))
    (sndT (fstT (var 1))) (pairT (var 0) (var 1))

theorem tupleColumn_at (T : PTm 3) (p d x l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.digit p
      (inst2 (tupleColumn T) j (args p d x l)) i ≐ rem (inst3 T i j (args p d x l)) p := by
  let F := inst3 T (var 0) (fstT (var 1)) (sndT (var 1)) (n := 2)
  have e : Γ ⊢[PRAAx] inst2 (tupleColumn T) j (args p d x l) ≐
      word F p d (pairT j (args p d x l)) := by
    unfold args tupleColumn
    simp only [inst2,subst_word,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_pair_simp using [subst_word]
  ipra_rw [e,read_word _ _ _ _ _ hp hi] using [subst_digit,rem,subst_ap2]
  apply congrAp2 remF _ (.eqRefl _)
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT j (args p d x l)] F ≐ _
  simp only [F,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst3]

theorem tuple_entry (T : PTm 3) (x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell p d (build (tupleColumn T) p d f x) l i j ≐
      rem (inst3 T i j (args p d x l)) p :=
  (build_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans (tupleColumn_at _ _ _ _ _ _ _ hp hi)

def sliceBody : PTm 3 :=
  let z := fstT (sndT (var 2))
  let a := fstT (sndT z)
  cell (fstT (fstT (var 2))) (fstT z) (sndT (sndT z)) (sndT (sndT (var 2))) (a+var 0) (a+var 1)

def slice (p d f a k A : PTm n) :=
  build (tupleColumn sliceBody) p k f (pairT d (pairT a A))

def within (a k i : PTm n) := le a i ⋏ lt i (a+k)

def insideValue (a k i x y : PTm n) := cut i a y (cut i (a+k) x y)

def insertEntry (p a k A l i j : PTm n) :=
  let u := eqb i j
  insideValue a k i (insideValue a k j (cell p k A l (monus i a) (monus j a)) u) u

def insertBody : PTm 3 :=
  let z := fstT (sndT (var 2))
  insertEntry (fstT (fstT (var 2))) (fstT z) (fstT (sndT z)) (sndT (sndT z))
    (sndT (sndT (var 2))) (var 0) (var 1)

def insertSquare (p d f a k A : PTm n) :=
  build (tupleColumn insertBody) p d f (pairT a (pairT k A))

ipra_subst slice [subst_build]
ipra_subst within
ipra_subst insideValue [subst_cut]
ipra_subst insertEntry [subst_eqb,subst_insideValue,subst_cell]
ipra_subst insertSquare [subst_build]

theorem slice_lt (d f a A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] lt (slice p d f a k A) (volume p k f) := build_lt _ _ _ _ _ hp hk

theorem insert_lt (f a k A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (insertSquare p d f a k A) (volume p d f) := build_lt _ _ _ _ _ hp hd

theorem slice_cell (d a A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell p k (slice p d f a k A) l i j ≐ cell p d A l (a+i) (a+j) := by
  refine (tuple_entry _ _ hp hl hi hj).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (Euler.rem_small hp (Euler.rem_lt hp _)))
  unfold args
  ipra_eval [sliceBody,subst_cell]

theorem insideValue_hit (x y : PTm n) (h : Γ ⊢[PRAAx] within a k i) :
    Γ ⊢[PRAAx] insideValue a k i x y ≐ x :=
  (cut_after _ _ h.andE₁).eqTrans (cut_before _ _ h.andE₂)

theorem insideValue_miss (x y : PTm n)
    (h : Γ ⊢[PRAAx] lt i a ⋎ le (a+k) i) :
    Γ ⊢[PRAAx] insideValue a k i x y ≐ y := by
  ipra_cases h as [low,high]
  · exact cut_before _ _ low
  exact (cut_after _ _ (le_trans (le_add_right _ _) high)).eqTrans (cut_after _ _ high)

theorem insert_cell (a k A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell p d (insertSquare p d f a k A) l i j ≐ rem (insertEntry p a k A l i j) p := by
  refine (tuple_entry _ _ hp hl hi hj).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  unfold args
  ipra_eval [insertBody,subst_insertEntry]

theorem within_add (a : PTm n) (h : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] within a k (a+i) :=
  .andI (le_add_right _ _) (by ipra_le! with [h])

theorem within_cases (a k i : PTm n) :
    Γ ⊢[PRAAx] within a k i ⋎ (lt i a ⋎ le (a+k) i) := by
  ipra_cases lt_or_le i a as [low,left]
  · exact .orI₂ (.orI₁ low)
  ipra_cases lt_or_le i (a+k) as [right,high] with [left]
  · exact .orI₁ (.andI left right)
  exact .orI₂ (.orI₂ high)

theorem offset_lt (fit : Γ ⊢[PRAAx] le (a+k) d) (h : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] lt (a+i) d := lt_of_lt_of_le (within_add a h).andE₂ fit

theorem unoffset_lt (h : Γ ⊢[PRAAx] within a k i) : Γ ⊢[PRAAx] lt (monus i a) k := by
  have e := eq_add_of_le h.andE₁
  ipra_le! with [e,h.andE₂]

theorem insert_inside (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (u : Γ ⊢[PRAAx] within a k i) (v : Γ ⊢[PRAAx] within a k j) :
    Γ ⊢[PRAAx] cell p d (insertSquare p d f a k A) l i j ≐
      cell p k A l (monus i a) (monus j a) := by
  exact (insert_cell _ _ _ hp hl hi hj).eqTrans
    ((congrAp2 remF ((insideValue_hit _ _ u).eqTrans (insideValue_hit _ _ v)) (.eqRefl _)).eqTrans
      (Euler.rem_small hp (Euler.rem_lt hp _)))

theorem insert_offset (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (fit : Γ ⊢[PRAAx] le (a+k) d)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell p d (insertSquare p d f a k A) l (a+i) (a+j) ≐ cell p k A l i j := by
  refine (insert_inside A hp hl (offset_lt fit hi) (offset_lt fit hj)
    (within_add _ hi) (within_add _ hj)).eqTrans ?_
  ipra_rw [add_monus',add_monus'] using [subst_cell]

theorem insert_outside (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (out : Γ ⊢[PRAAx] (lt i a ⋎ le (a+k) i) ⋎ (lt j a ⋎ le (a+k) j)) :
    Γ ⊢[PRAAx] cell p d (insertSquare p d f a k A) l i j ≐ eqb i j := by
  have h : Γ ⊢[PRAAx] insertEntry p a k A l i j ≐ eqb i j := by
    ipra_cases out as [left,right]
    · exact insideValue_miss _ _ left
    ipra_cases within_cases a k i as [hit,miss] with [right]
    · exact (insideValue_hit _ _ hit).eqTrans (insideValue_miss _ _ right)
    exact insideValue_miss _ _ miss
  exact (insert_cell _ _ _ hp hl hi hj).eqTrans ((congrAp2 remF h (.eqRefl _)).eqTrans
    (Euler.rem_small hp (by ipra_le! with [hp,Common.eqb_le_one i j])))

theorem slice_insert (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] le (a+k) d) (ha : Γ ⊢[PRAAx] lt A (volume p k f)) :
    Γ ⊢[PRAAx] slice p d f a k (insertSquare p d f a k A) ≐ A := by
  refine cells_ext hp hk (slice_lt _ _ _ _ hp hk) ha ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp,fit] using [subst_slice,subst_insertSquare,subst_cell]
  exact (slice_cell _ _ _ hp hl hi hj).eqTrans (insert_offset _ hp hl fit hi hj)

#print axioms slice_cell
#print axioms insert_offset
#print axioms insert_outside
#print axioms slice_insert

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
