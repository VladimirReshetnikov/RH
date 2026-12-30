import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.BoundedSumSearch
import IPRADerivations.Foundations.FilteredRankBound
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Enumerating the boundary of a signed box

A word has two blocks of H digits in radix 2r+1. Each digit d represents
the signed pair (d,r). For r positive, keep the words passing a support test
with a coordinate of absolute value r. The index witnessing this is
shared between the two blocks. The origin is handled separately. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Combinatorics.SignedBoxShell

open_ipra
open LeanProofs.IPRA.Common (ad)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero ne_zero_of_one_le one_le_of_mul_left one_le_of_mul_right)
open BoundedReflection (wit wit_of_sum_ne_zero one_ne_zero)
open FilteredEnumeration (rank sel rank_cap sel_spec sel_rank rank_lt_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H r w k t p : PTm n} {E : PTm 3}

def radix (r : PTm n) := succ (two*r)
def capacity (H r : PTm n) := pw (radix r) (two*H)
def first (r w k : PTm n) := dg (radix r) k w
def second (H r w k : PTm n) := first r w (H+k)

def boundary (H r w k : PTm n) :=
  (ad (first r w k) r ≐ r) ⋎ (ad (second H r w k) r ≐ r)

ipra_subst radix [two]
ipra_subst capacity [subst_radix,two,pw]
ipra_subst first [dg,subst_radix]
ipra_subst second [subst_first]
ipra_subst boundary [ad,subst_first,subst_second]

theorem first_lt (r w k : PTm n) : Γ ⊢[PRAAx] lt (first r w k) (radix r) :=
  FiniteSetExponential.dg_lt (Common.succ_pos (two*r)) k w

theorem second_lt (H r w k : PTm n) : Γ ⊢[PRAAx] lt (second H r w k) (radix r) :=
  first_lt r w (H+k)

theorem first_le (r w k : PTm n) : Γ ⊢[PRAAx] le (ad (first r w k) r) r := by
  refine NaturalDistance.absd_le ?_ (le_add_left _ _)
  have h : Γ ⊢[PRAAx] le (first r w k) (two*r) :=
    Common.le_of_lt_succ (first_lt r w k)
  exact le_congr (.eqRefl _) (by ipra_ring) h

theorem second_le (H r w k : PTm n) : Γ ⊢[PRAAx] le (ad (second H r w k) r) r :=
  first_le r w (H+k)

/-- At index k count the blocks which reach the boundary. -/
def hit : PTm 2 :=
  let k : PTm 2 := var 0
  let w : PTm 2 := fstT (var 1)
  let H : PTm 2 := fstT (sndT (var 1))
  let r : PTm 2 := sndT (sndT (var 1))
  eqb (ad (first r w k) r) r + eqb (ad (second H r w k) r) r

/-- The support test E reads the word, radius and fixed data. -/
def test (E : PTm 3) : PTm 2 :=
  let q := fstT (var 1)
  let r := sndT q
  r * inst3 E (var 0) r (sndT (var 1)) * ap2 (sumF hit) (fstT q) (pairT (var 0) q)

def witness (H r w : PTm n) := wit hit H (pairT w (pairT H r))
def index (E : PTm 3) (H r p w : PTm n) := rank (test E) w (pairT (pairT H r) p)
def size (E : PTm 3) (H r p : PTm n) := index E H r p (capacity H r)
def word (E : PTm 3) (H r p t : PTm n) := sel (test E) t (capacity H r) (pairT (pairT H r) p)

ipra_subst witness [wit]
ipra_subst index [rank]
ipra_subst size [subst_index,subst_capacity]
ipra_subst word [sel,wit,subst_capacity]

theorem hit_at (H r w k : PTm n) :
    Γ ⊢[PRAAx] inst2 hit k (pairT w (pairT H r)) ≐
      eqb (ad (first r w k) r) r + eqb (ad (second H r w k) r) r := by
  ipra_eval! [hit,subst_first,subst_second,ad,subst_eqb]

theorem test_at (E : PTm 3) (H r p w : PTm n) :
    Γ ⊢[PRAAx] inst2 (test E) w (pairT (pairT H r) p) ≐
      r * inst3 E w r p * ap2 (sumF hit) H (pairT w (pairT H r)) := by
  ipra_eval! [test,subst_inst3,subst_ap2]

theorem boundary_of_hit
    (h : Γ ⊢[PRAAx] neg (inst2 hit k (pairT w (pairT H r)) ≐ zero)) :
    Γ ⊢[PRAAx] boundary H r w k := by
  refine .orE (eq_or_ne (ad (first r w k) r) r) (.orI₁ Prf.hyp0) ?_
  refine .orI₂ (Common.eq_of_eqb_ne (.impI (h.wk.wk.impE ?_)))
  exact (hit_at H r w k).eqTrans ((congrAdd (eqb_of_ne Prf.hyp1) Prf.hyp0).eqTrans (zero_add _))

theorem size_le (E : PTm 3) (H r p : PTm n) :
    Γ ⊢[PRAAx] le (size E H r p) (capacity H r) :=
  rank_cap (test E) (capacity H r) (pairT (pairT H r) p)

theorem word_lt (ht : Γ ⊢[PRAAx] lt t (size E H r p)) :
    Γ ⊢[PRAAx] lt (word E H r p t) (capacity H r) :=
  (sel_spec (test E) (P := capacity H r) (p := pairT (pairT H r) p) ht).andE₁

theorem positive (ht : Γ ⊢[PRAAx] lt t (size E H r p)) :
    Γ ⊢[PRAAx] le one (r * inst3 E (word E H r p t) r p *
      ap2 (sumF hit) H (pairT (word E H r p t) (pairT H r))) := by
  have h := (sel_spec (test E) (P := capacity H r) (p := pairT (pairT H r) p) ht).andE₂.andE₁
  exact le_congr (.eqRefl _) (test_at E H r p _) (one_le_of_ne_zero h)

theorem supported (ht : Γ ⊢[PRAAx] lt t (size E H r p)) :
    Γ ⊢[PRAAx] le one r ⋏ le one (inst3 E (word E H r p t) r p) := by
  have h := one_le_of_mul_left (positive ht)
  exact .andI (one_le_of_mul_left h) (one_le_of_mul_right h)

theorem size_zero (E : PTm 3) (H p : PTm n) :
    Γ ⊢[PRAAx] size E H zero p ≐ zero := by
  refine .orE (eq_or_ne (size E H zero p) zero) Prf.hyp0 ?_
  ipra_branch nz
  have hr := (supported (t := zero) (E := E) (H := H) (r := zero) (p := p)
    (one_le_of_ne_zero nz)).andE₁
  exact .botE _ ((ne_zero_of_one_le hr).impE (.eqRefl zero))

theorem witness_spec (ht : Γ ⊢[PRAAx] lt t (size E H r p)) :
    Γ ⊢[PRAAx] lt (witness H r (word E H r p t)) H ⋏
      boundary H r (word E H r p t) (witness H r (word E H r p t)) := by
  have found := wit_of_sum_ne_zero hit (ne_zero_of_one_le (one_le_of_mul_right (positive ht)))
  exact .andI found.andE₁ (boundary_of_hit found.andE₂)

theorem index_word (ht : Γ ⊢[PRAAx] lt t (size E H r p)) :
    Γ ⊢[PRAAx] index E H r p (word E H r p t) ≐ t :=
  (sel_spec (test E) (P := capacity H r) (p := pairT (pairT H r) p) ht).andE₂.andE₂

theorem sum_of_boundary (hk : Γ ⊢[PRAAx] lt k H) (h : Γ ⊢[PRAAx] boundary H r w k) :
    Γ ⊢[PRAAx] neg (ap2 (sumF hit) H (pairT w (pairT H r)) ≐ zero) := by
  refine .impI ?_
  ipra_branch miss
  have z := (hit_at H r w k).eqSymm.eqTrans
    (sum_zero_elim hit miss hk.wk)
  refine .orE h.wk ?_ ?_
  · exact one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans (Common.add_eq_zero_left z.wk))
  · exact one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans (Common.add_eq_zero_right z.wk))

/-- Every supported word on a positive shell occurs at its rank. -/
theorem complete (hw : Γ ⊢[PRAAx] lt w (capacity H r)) (hr : Γ ⊢[PRAAx] le one r)
    (he : Γ ⊢[PRAAx] le one (inst3 E w r p))
    (hk : Γ ⊢[PRAAx] lt k H) (h : Γ ⊢[PRAAx] boundary H r w k) :
    Γ ⊢[PRAAx] lt (index E H r p w) (size E H r p) ⋏ (word E H r p (index E H r p w) ≐ w) := by
  have keep := ne_zero_of_one_le (le_congr (.eqRefl _) (test_at E H r p w).eqSymm
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hr he) (one_le_of_ne_zero (sum_of_boundary hk h))))
  exact .andI (rank_lt_size (test E) hw keep) (sel_rank (test E) hw keep)

#print axioms size_zero
#print axioms supported
#print axioms index_word
#print axioms size_le
#print axioms witness_spec
#print axioms complete

end LeanProofs.IPRA.Combinatorics.SignedBoxShell
