import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleOrbitStabilizer

/-! # Numbering the columns obtained from a stabilizer

For fixed x and y, the pair (xg, yhg) determines both h and g.
Reading the quotient recovers g first, then the remainder gives h. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total total_pos args subst_args move move_lt move_congr move_cancel subst_move)
open LeanProofs.IPRA.Foundations.BoundedInverse (bounded_injective_at)
open LeanProofs.IPRA.BlockSum (qr_block)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f x y a b h g : PTm n}

def shiftPair (p d f x y h g : PTm n) :=
  let mul := move false p d f
  mul x g*total p d f + mul (mul y h) g

ipra_subst shiftPair [subst_move,subst_total]

variable (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f))
    (hh : Γ ⊢[PRAAx] lt h (total p d f)) (hg : Γ ⊢[PRAAx] lt g (total p d f))

section
include hp hx hy hh hg

theorem shiftPair_lt :
    Γ ⊢[PRAAx] lt (shiftPair p d f x y h g) (total p d f * total p d f) :=
  Order.mul_add_lt_mul (move_lt false hp hx hg) (move_lt false hp (move_lt false hp hy hh) hg)

theorem shiftPair_injective (ha : Γ ⊢[PRAAx] lt a (total p d f))
    (hb : Γ ⊢[PRAAx] lt b (total p d f))
    (e : Γ ⊢[PRAAx] shiftPair p d f x y h g ≐ shiftPair p d f x y a b) :
    Γ ⊢[PRAAx] h ≐ a ⋏ g ≐ b := by
  have pos := Common.pos_of_one_le (total_pos d f hp)
  have yh := move_lt false hp hy hh
  have ya := move_lt false hp hy ha
  have u := qr_block (i := move false p d f x g) pos (move_lt false hp yh hg)
  have v := qr_block (i := move false p d f x b) pos (move_lt false hp ya hb)
  have q := u.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans v.andE₁)
  have r := u.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans v.andE₂)
  have eq := move_cancel hp hx hg hb q
  have s := r.eqTrans (move_congr false p d f (.eqRefl _) eq.eqSymm)
  exact .andI (move_cancel hp hy hh ha (move_right_cancel hp yh ya hg s)) eq

end

variable {H N c : PTm 2} {s u v r z j k l : PTm n}

def shiftData (p d f s u v : PTm n) := pairT (args p d f) (pairT s (pairT u v))

def shifted (H N : PTm 2) (p d f s u v j k : PTm n) :=
  let m := total p d f
  shiftPair p d f (quo j m) (rem j m) (inst2 H (quo k s) u) (inst2 N (rem k s) v)

ipra_subst shiftData [subst_args]
ipra_subst shifted [subst_shiftPair,subst_total,subst_inst2,quo,rem,subst_ap2]

def orbitPositions (H N : PTm 2) : PTm 2 :=
  let t := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  shifted H N (fstT t) (fstT (sndT t)) (sndT (sndT t))
    (fstT w) (fstT (sndT w)) (sndT (sndT w)) (fstT (var 1)) (var 0)

theorem orbitPositions_at (H N : PTm 2) (p d f s u v j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbitPositions H N) k (pairT j (shiftData p d f s u v)) ≐
      shifted H N p d f s u v j k := by
  ipra_eval! [orbitPositions,shiftData,args,subst_shifted]

variable (right : Γ ⊢[PRAAx] orbitFixes false c H p d f z r u)
    (normal : Γ ⊢[PRAAx] orbitFixes true c N p d f z s v)
    (hj : Γ ⊢[PRAAx] lt j (total p d f*total p d f)) (hk : Γ ⊢[PRAAx] lt k (r*s))

include hp right normal hj hk

theorem orbitPositions_lt :
    Γ ⊢[PRAAx] lt (inst2 (orbitPositions H N) k (pairT j (shiftData p d f s u v)))
      (total p d f*total p d f) := by
  have m := Common.pos_of_one_le (total_pos d f hp)
  have t := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hk))
  have q := Division.quo_lt_of_lt_mul t (lt_congr (.eqRefl _) (mul_comm _ _) hk)
  exact lt_congr (orbitPositions_at _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (shiftPair_lt hp (Division.quo_lt_of_lt_mul m hj) (div_mod_at m).andE₂
      (orbitFixes.rank_lt right q) (orbitFixes.rank_lt normal (div_mod_at t).andE₂))

theorem orbitPositions_injective (hl : Γ ⊢[PRAAx] lt l (r*s))
    (eq : let t := pairT j (shiftData p d f s u v)
          Γ ⊢[PRAAx] inst2 (orbitPositions H N) k t ≐ inst2 (orbitPositions H N) l t) :
    Γ ⊢[PRAAx] k ≐ l := by
  have m := Common.pos_of_one_le (total_pos d f hp)
  have t := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hk))
  have qk := Division.quo_lt_of_lt_mul t (lt_congr (.eqRefl _) (mul_comm _ _) hk)
  have ql := Division.quo_lt_of_lt_mul t (lt_congr (.eqRefl _) (mul_comm _ _) hl)
  have dk := div_mod_at (x := k) t
  have dl := div_mod_at (x := l) t
  have e := (orbitPositions_at H N p d f s u v j k).eqSymm.eqTrans
    (eq.eqTrans (orbitPositions_at H N p d f s u v j l))
  have pair := shiftPair_injective hp (Division.quo_lt_of_lt_mul m hj) (div_mod_at (x := j) m).andE₂
    (orbitFixes.rank_lt right qk) (orbitFixes.rank_lt normal dk.andE₂)
    (orbitFixes.rank_lt right ql) (orbitFixes.rank_lt normal dl.andE₂) e
  have a := bounded_injective_at H _ _ _ _ right.andE₂.andE₁ qk ql pair.andE₁
  have b := bounded_injective_at N _ _ _ _ normal.andE₂.andE₁ dk.andE₂ dl.andE₂ pair.andE₂
  exact dk.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) a) b).eqTrans dl.andE₁.eqSymm)

#print axioms orbitPositions_at
#print axioms orbitPositions_lt
#print axioms orbitPositions_injective
#print axioms shiftPair_lt
#print axioms shiftPair_injective

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
