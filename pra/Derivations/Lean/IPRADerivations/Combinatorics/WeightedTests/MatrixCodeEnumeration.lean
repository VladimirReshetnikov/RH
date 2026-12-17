import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeFilter
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Number the simultaneous invertible tuples from zero

The filtered list starts at the joint identity. Selection followed by
ranking recovers the index. Ranking followed by selection recovers
every valid code, including the unique code when the tuple is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j g h : PTm n}

open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank sel sel_spec rank_lt_size sel_rank rank_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode
  (count subst_count count_le subst_sel)

def total (q p d f : PTm n) := count keep (pw (q*p) (d*d*f)) (args q p d f)

def code (q p d f i : PTm n) :=
  switch q p d f (sel keep i (pw (q*p) (d*d*f)) (args q p d f))

def index (q p d f a : PTm n) := rank keep (switch q p d f a) (args q p d f)

ipra_subst total [subst_count,pw,subst_args]
ipra_subst code [subst_switch,subst_sel,pw,subst_args]
ipra_subst index [rank,subst_switch,subst_args]

theorem total_le (q p d f : PTm n) :
    Γ ⊢[PRAAx] le (total q p d f) (pw (q*p) (d*d*f)) := count_le _ _ _

theorem code_valid (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] valid q p d f (code q p d f i) :=
  kept_valid (sel_spec keep hi).andE₂.andE₁

theorem index_code (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] index q p d f (code q p d f i) ≐ i := by
  unfold index code
  exact (congrAp2 _ (switch_twice _ _ _ _ _) (.eqRefl _)).eqTrans (sel_spec keep hi).andE₂.andE₂

theorem retained (ha : Γ ⊢[PRAAx] valid q p d f a) :
    Γ ⊢[PRAAx] neg (inst2 keep (switch q p d f a) (args q p d f) ≐ zero) := by
  apply valid_kept
  ipra_rw [switch_twice] using [subst_valid]
  exact ha

theorem index_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) :
    Γ ⊢[PRAAx] lt (index q p d f a) (total q p d f) :=
  rank_lt_size keep (switch_lt hq hp ha) (retained ha)

theorem code_index (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) :
    Γ ⊢[PRAAx] code q p d f (index q p d f a) ≐ a := by
  unfold code index
  have e := sel_rank keep (switch_lt hq hp ha) (retained ha)
  ipra_rw [e] using [subst_switch]
  exact switch_twice _ _ _ _ _

theorem index_origin (q p d f : PTm n) :
    Γ ⊢[PRAAx] index q p d f (origin q p d f) ≐ zero := by
  have e : Γ ⊢[PRAAx] switch q p d f (origin q p d f) ≐ zero := by
    ipra_rw [(switch_zero q p d f).eqSymm] using [subst_switch]
    exact switch_twice _ _ _ _ _
  exact (congrAp2 _ e (.eqRefl _)).eqTrans (rank_zero keep _)

theorem total_pos (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (total q p d f) :=
  lt_congr (index_origin q p d f) (.eqRefl _) (index_lt hq hp (origin_valid d f hq hp))

theorem code_zero (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] code q p d f zero ≐ origin q p d f := by
  have e := code_index hq hp (origin_valid d f hq hp)
  ipra_rw [index_origin] at e using [subst_code]
  exact e

#print axioms index_code
#print axioms code_index
#print axioms total_pos
#print axioms code_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
