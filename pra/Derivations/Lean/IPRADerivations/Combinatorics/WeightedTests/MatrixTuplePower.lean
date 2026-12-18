import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePacking
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Reindex matrix tuples by the power of the one-place enumeration

Filtering after swapping the identity need not preserve digit order.
The two changes of radix below give an explicit permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds size_eq)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f a : PTm n}

theorem expand_compress (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] expand q d f (compress q d f a) ≐ a := by
  refine digit_ext (size_pos d (le_trans Common.one_le_two hq))
    (expand_valid d f _ hq).andE₁ ha.andE₁ ?_
  ipra_enter [hj] with [hq,ha] using [subst_valid,subst_digit,subst_size,subst_expand,subst_compress]
  refine (expand_get _ _ hq hj).eqTrans ?_
  ipra_rw [compress_get hq ha hj] using [subst_code]
  exact code_index hq (single_valid (get_unit ha hj))

theorem compress_expand (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] lt a (pw (total q d one) f)) :
    Γ ⊢[PRAAx] compress q d f (expand q d f a) ≐ a := by
  have valid := expand_valid d f a hq
  refine digit_ext (total_pos d one hq) (compress_lt hq valid) ha ?_
  ipra_enter [hj] with [hq,valid] using [subst_valid,subst_digit,subst_total,subst_expand,subst_compress]
  refine (compress_get hq valid hj).eqTrans ?_
  ipra_rw [expand_get _ _ hq hj] using [subst_index]
  exact index_code (rank_digit_lt _ _ _ hq)

def toPower : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  compress q d f (code q d f (var 0))

def ofPower : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  index q d f (expand q d f (var 0))

theorem toPower_at (q d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 toPower i (args q d f) ≐ compress q d f (code q d f i) := by
  ipra_eval [toPower,args,subst_compress,subst_code]

theorem ofPower_at (q d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 ofPower i (args q d f) ≐ index q d f (expand q d f i) := by
  ipra_eval [ofPower,args,subst_index,subst_expand]

theorem embeds_power (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] embeds toPower ofPower (total q d f) (pw (total q d one) f) (args q d f) := by
  unfold embeds
  ipra_enter [hi] with [hq] using [subst_total,subst_args,subst_inst2,pw]
  have ok := code_valid hi
  ipra_rw [toPower_at,ofPower_at,expand_compress hq ok] using [subst_inst2,subst_index]
  exact .andI (compress_lt hq ok) (index_code hi)

theorem embeds_tuples (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] embeds ofPower toPower (pw (total q d one) f) (total q d f) (args q d f) := by
  unfold embeds
  ipra_enter [hi] with [hq] using [subst_total,subst_args,subst_inst2,pw]
  ipra_scope i sh Δ shifting [d,f]
  have ok := expand_valid d' f' i hq
  ipra_rw [ofPower_at,toPower_at,code_index hq ok] using [subst_inst2,subst_compress]
  exact .andI (index_lt hq ok) (compress_expand hq hi)

theorem total_power (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] total q d f ≐ pw (total q d one) f :=
  size_eq (embeds_power d f hq) (embeds_tuples d f hq)

theorem permutes_power (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] permutes toPower ofPower (total q d f) (args q d f) :=
  of_embeddings (embeds_power d f hq) (embeds_tuples d f hq)

#print axioms total_power
#print axioms permutes_power

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
