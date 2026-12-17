import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeRelative

/-! # A tuple of invertible residue matrices in one integer

Each place holds a single bounded matrix. The empty tuple is allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d f a b v i j : PTm n}

def limit (q d f : PTm n) := pw (size q d) f
def get (q d a j : PTm n) := digit (size q d) a j

def valid (q d f a : PTm n) :=
  lt a (limit q d f) ⋏ Fm.all (lt (var 0) (Syn.shift f) ⟶
    isUnit (Syn.shift q) (Syn.shift d) (get (Syn.shift q) (Syn.shift d) (Syn.shift a) (var 0)))

ipra_subst limit [pw,subst_size]
ipra_subst get [subst_digit,subst_size]
ipra_subst valid [Syn.shift_subst,Syn.subst_shift,subst_limit,subst_get,subst_isUnit]

theorem get_unit (ha : Γ ⊢[PRAAx] valid q d f a) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] isUnit q d (get q d a j) := by
  have row := ha.andE₂
  ipra_elim row at j with [hj] using [subst_isUnit,subst_get]

theorem size_pos (d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (size q d) := pw_one_le (pw_one_le hq d) d

theorem limit_pos (d f : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (limit q d f) := pw_one_le (size_pos d hq) f

theorem get_congr (q d j : PTm n) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] get q d a j ≐ get q d b j := by
  ipra_rw [e] using [subst_get]

theorem valid_congr (ha : Γ ⊢[PRAAx] valid q d f a) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] valid q d f b := by
  ipra_rw [e.eqSymm] using [subst_valid]
  exact ha

def constant : PTm 2 := identity (fstT (var 1)) (sndT (var 1))
def origin (q d f : PTm n) := packed constant f (pairT q d) (size q d)
ipra_subst origin [subst_packed,subst_size]

theorem constant_at (q d i : PTm n) :
    Γ ⊢[PRAAx] inst2 constant i (pairT q d) ≐ identity q d := by
  ipra_eval [constant,subst_identity]

private theorem constant_lt (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      lt (inst2 constant (var 0) (Syn.shift (pairT q d))) (Syn.shift (size q d))) := by
  ipra_enter [_hj] with [hq] using [subst_size]
  exact lt_congr (constant_at _ _ _).eqSymm (.eqRefl _) (identity_lt _ hq)

theorem origin_get (d : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] get q d (origin q d f) j ≐ identity q d :=
  (packed_digit _ _ _ _ _ (constant_lt d f hq) hj).eqTrans (constant_at _ _ _)

theorem origin_valid (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] valid q d f (origin q d f) := by
  refine .andI (packed_lt _ _ _ _ (constant_lt d f hq)) ?_
  ipra_enter [hj] with [hq] using [subst_isUnit,subst_get,subst_origin]
  ipra_rw [origin_get _ hq hj] using [subst_isUnit]
  exact identity_unit _ hq

#print axioms get_unit
#print axioms origin_valid

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
