import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTest
import IPRADerivations.Combinatorics.IndexSwap
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Enumerate invertible matrix tuples at one modulus

Swap the identity with zero before filtering. This makes the
identity the initial rank for every tuple length, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Combinatorics.IndexSwap (swap subst_swap swap_lt swap_left twice)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank sel sel_spec rank_lt_size sel_rank rank_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode
  (count subst_count count_le subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f a i : PTm n}

def args (q d f : PTm n) := pairT q (pairT d f)
def switch (q d f a : PTm n) := swap zero (origin q d f) a

def keep : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  eqb (check q d f (switch q d f (var 0))) (pairT one one)

def total (q d f : PTm n) := count keep (limit q d f) (args q d f)
def code (q d f i : PTm n) := switch q d f (sel keep i (limit q d f) (args q d f))
def index (q d f a : PTm n) := rank keep (switch q d f a) (args q d f)

ipra_subst args
ipra_subst switch [subst_swap,subst_origin]
ipra_subst total [subst_count,subst_limit,subst_args]
ipra_subst code [subst_switch,subst_sel,subst_limit,subst_args]
ipra_subst index [rank,subst_switch,subst_args]

theorem keep_at (q d f a : PTm n) :
    Γ ⊢[PRAAx] inst2 keep a (args q d f) ≐ eqb (check q d f (switch q d f a)) (pairT one one) := by
  ipra_eval [keep,args,subst_eqb,subst_check,subst_switch]

theorem kept_valid (h : Γ ⊢[PRAAx] neg (inst2 keep a (args q d f) ≐ zero)) :
    Γ ⊢[PRAAx] valid q d f (switch q d f a) := by
  ipra_rw [keep_at] at h using [subst_eqb]
  exact check_valid (read_eqb h)

theorem switch_twice (q d f a : PTm n) :
    Γ ⊢[PRAAx] switch q d f (switch q d f a) ≐ a := twice _ _ _

theorem retained (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] neg (inst2 keep (switch q d f a) (args q d f) ≐ zero) := by
  have h := valid_check (valid_congr ha (switch_twice q d f a).eqSymm)
  have e := (keep_at q d f _).eqTrans (eqb_of_eq h)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem switch_lt (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] lt (switch q d f a) (limit q d f) :=
  swap_lt (limit_pos d f (le_trans Common.one_le_two hq)) (origin_valid d f hq).andE₁ ha.andE₁

theorem total_le (q d f : PTm n) : Γ ⊢[PRAAx] le (total q d f) (limit q d f) :=
  count_le _ _ _

theorem code_valid (hi : Γ ⊢[PRAAx] lt i (total q d f)) :
    Γ ⊢[PRAAx] valid q d f (code q d f i) :=
  kept_valid (sel_spec keep hi).andE₂.andE₁

theorem index_code (hi : Γ ⊢[PRAAx] lt i (total q d f)) :
    Γ ⊢[PRAAx] index q d f (code q d f i) ≐ i :=
  (congrAp2 _ (switch_twice _ _ _ _) (.eqRefl _)).eqTrans (sel_spec keep hi).andE₂.andE₂

theorem index_lt (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] lt (index q d f a) (total q d f) :=
  rank_lt_size keep (switch_lt hq ha) (retained ha)

theorem code_index (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] code q d f (index q d f a) ≐ a := by
  unfold code index
  ipra_rw [sel_rank keep (switch_lt hq ha) (retained ha)] using [subst_switch]
  exact switch_twice _ _ _ _

theorem index_origin (q d f : PTm n) :
    Γ ⊢[PRAAx] index q d f (origin q d f) ≐ zero :=
  (congrAp2 _ (IndexSwap.swap_right zero (origin q d f)) (.eqRefl _)).eqTrans (rank_zero keep _)

theorem total_pos (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le one (total q d f) :=
  lt_congr (index_origin q d f) (.eqRefl _) (index_lt hq (origin_valid d f hq))

theorem code_zero (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] code q d f zero ≐ origin q d f := by
  have e := code_index hq (origin_valid d f hq)
  ipra_rw [index_origin] at e using [subst_code]
  exact e

#print axioms index_code
#print axioms code_index
#print axioms total_pos
#print axioms code_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
