import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePlace

/-! # Change from matrix codes to one-place ranks in each digit -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f a j : PTm n}

def packRank : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let a := sndT (sndT (var 1))
  index q d one (get q d a (var 0))

def packCode : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let a := sndT (sndT (var 1))
  code q d one (digit (total q d one) a (var 0))

def compress (q d f a : PTm n) := packed packRank f (args q d a) (total q d one)
def expand (q d f a : PTm n) := packed packCode f (args q d a) (size q d)

ipra_subst compress [subst_packed,subst_args,subst_total]
ipra_subst expand [subst_packed,subst_args,subst_size]

theorem packRank_at (q d a j : PTm n) :
    Γ ⊢[PRAAx] inst2 packRank j (args q d a) ≐ index q d one (get q d a j) := by
  ipra_eval [packRank,args,subst_index,subst_get]

theorem packCode_at (q d a j : PTm n) :
    Γ ⊢[PRAAx] inst2 packCode j (args q d a) ≐ code q d one (digit (total q d one) a j) := by
  ipra_eval [packCode,args,subst_code,subst_digit,subst_total]

private theorem rank_bounds (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      lt (inst2 packRank (var 0) (Syn.shift (args q d a))) (Syn.shift (total q d one))) := by
  ipra_enter [hj] with [hq,ha] using [subst_args,subst_valid,subst_total]
  exact lt_congr (packRank_at _ _ _ _).eqSymm (.eqRefl _)
    (index_lt hq (single_valid (get_unit ha hj)))

theorem rank_digit_lt (d a j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (digit (total q d one) a j) (total q d one) :=
  (div_mod_at (Common.pos_of_one_le (total_pos d one hq))).andE₂

private theorem code_bounds (d f a : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      lt (inst2 packCode (var 0) (Syn.shift (args q d a))) (Syn.shift (size q d))) := by
  ipra_enter [_hj] with [hq] using [subst_args,subst_size]
  exact lt_congr (packCode_at _ _ _ _).eqSymm (.eqRefl _)
    (single_unit (rank_digit_lt _ _ _ hq)).andE₁

theorem compress_lt (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] lt (compress q d f a) (pw (total q d one) f) :=
  packed_lt _ _ _ _ (rank_bounds hq ha)

theorem compress_get (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] digit (total q d one) (compress q d f a) j ≐ index q d one (get q d a j) :=
  (packed_digit _ _ _ _ _ (rank_bounds hq ha) hj).eqTrans (packRank_at _ _ _ _)

theorem expand_get (d a : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] get q d (expand q d f a) j ≐ code q d one (digit (total q d one) a j) :=
  (packed_digit _ _ _ _ _ (code_bounds d f a hq) hj).eqTrans (packCode_at _ _ _ _)

theorem expand_valid (d f a : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] valid q d f (expand q d f a) := by
  refine .andI (packed_lt _ _ _ _ (code_bounds d f a hq)) ?_
  ipra_enter [hj] with [hq] using [subst_isUnit,subst_get,subst_expand]
  ipra_rw [expand_get _ _ hq hj] using [subst_isUnit]
  exact single_unit (rank_digit_lt _ _ _ hq)

#print axioms compress_get
#print axioms expand_valid

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
