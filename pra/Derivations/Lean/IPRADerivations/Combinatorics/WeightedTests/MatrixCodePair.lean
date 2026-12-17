import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTranslation
import IPRADerivations.Core.BlockSum

/-! # Store two tuples using the exact product of their capacities

The second tuple is the low digit, so the two moduli need not be
coprime. The combined code fits below (qp)^(d²f). -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open Tuple (limit limit_pos subst_limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j : PTm n}

def join (p d f a b : PTm n) := a * limit p d f + b
def left (p d f v : PTm n) := quo v (limit p d f)
def right (p d f v : PTm n) := rem v (limit p d f)
def valid (q p d f v : PTm n) :=
  Tuple.valid q d f (left p d f v) ⋏ Tuple.valid p d f (right p d f v)

ipra_subst join [subst_limit]
ipra_subst left [quo,subst_limit]
ipra_subst right [rem,subst_limit]
ipra_subst valid [Tuple.subst_valid,subst_left,subst_right]

theorem read_join (a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hb : Γ ⊢[PRAAx] lt b (limit p d f)) :
    Γ ⊢[PRAAx] (left p d f (join p d f a b) ≐ a) ⋏ (right p d f (join p d f a b) ≐ b) :=
  BlockSum.qr_block (Common.pos_of_one_le (limit_pos d f hp)) hb

theorem join_read (d f v : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] join p d f (left p d f v) (right p d f v) ≐ v :=
  (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans
    (div_mod_at (Common.pos_of_one_le (limit_pos d f hp))).andE₁.eqSymm

theorem join_valid (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] Tuple.valid q d f a) (hb : Γ ⊢[PRAAx] Tuple.valid p d f b) :
    Γ ⊢[PRAAx] valid q p d f (join p d f a b) := by
  have pair := read_join a hp hb.andE₁
  exact .andI (Tuple.valid_congr ha pair.andE₁.eqSymm) (Tuple.valid_congr hb pair.andE₂.eqSymm)

theorem limit_eq (q d f : PTm n) :
    Γ ⊢[PRAAx] limit q d f ≐ pw q (d*d*f) := by
  unfold limit size
  exact (congrAp2 powF (.eqRefl _) (pw_pow q d d)).eqTrans (pw_pow q _ _)

theorem capacity (q p d f : PTm n) :
    Γ ⊢[PRAAx] limit q d f * limit p d f ≐ pw (q*p) (d*d*f) :=
  (congrMul (limit_eq _ _ _) (limit_eq _ _ _)).eqTrans (pw_mul_bases _ _ _).eqSymm

theorem valid_lt (hp : Γ ⊢[PRAAx] le one p) (hv : Γ ⊢[PRAAx] valid q p d f v) :
    Γ ⊢[PRAAx] lt v (pw (q*p) (d*d*f)) :=
  lt_congr (join_read d f v hp) (capacity q p d f)
    (Order.mul_add_lt_mul hv.andE₁.andE₁ hv.andE₂.andE₁)

def origin (q p d f : PTm n) := join p d f (Tuple.origin q d f) (Tuple.origin p d f)
ipra_subst origin [subst_join,Tuple.subst_origin]

theorem origin_valid (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] valid q p d f (origin q p d f) :=
  join_valid (le_trans Common.one_le_two hp) (Tuple.origin_valid d f hq) (Tuple.origin_valid d f hp)

#print axioms valid_lt
#print axioms origin_valid

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
