import IPRADerivations.Combinatorics.BinomialDisjoint
import IPRADerivations.Combinatorics.StirlingInclusion
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder

/-! # Disjoint selections and degree shifts for guarded binomial coefficients

The two orders of selection agree on a whole square of indices.
Outside the triangle, either the first selection is too large or
the second exceeds the remaining capacity. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Combinatorics.Vandermonde

open_ipra
open Binomial (binom binom_disjoint)
open Stirling (gle_of_le)
open StirlingInclusion (absorb_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

theorem gb_eq_binom (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] gb m i ≐ binom m i :=
  (congrMul (gle_of_le hi) (.eqRefl _)).eqTrans (one_mul _)

private theorem on_triangle (h : Γ ⊢[PRAAx] le (i+j) m) :
    Γ ⊢[PRAAx] gb m i * gb (monus m i) j ≐ binom m i * binom (monus m i) j := by
  have hi := le_trans (le_add_right i j) h
  have hj := le_of_add_le_add_right
    (le_congr (add_comm i j) ((eq_add_of_le hi).eqTrans (add_comm _ _)) h)
  exact congrMul (gb_eq_binom hi) (gb_eq_binom hj)

theorem gb_disjoint_zero (h : Γ ⊢[PRAAx] lt m (i+j)) :
    Γ ⊢[PRAAx] gb m i * gb (monus m i) j ≐ zero := by
  ipra_rcases lt_or_le m i as hi | hi with [h]
  · exact mul_eq_zero_of_left (gb_above hi)
  · exact mul_eq_zero_of_right (gb_above (Order.monus_lt_of_le_of_lt_add hi h))

theorem gb_disjoint (m i j : PTm n) :
    Γ ⊢[PRAAx] gb m i * gb (monus m i) j ≐ gb m j * gb (monus m j) i := by
  ipra_rcases lt_or_le m (i+j) as outside | inside
  · exact (gb_disjoint_zero outside).eqTrans
      (gb_disjoint_zero (lt_congr (.eqRefl m) (add_comm i j) outside)).eqSymm
  · exact (on_triangle inside).eqTrans ((binom_disjoint inside).eqTrans
      (on_triangle (le_congr (add_comm i j) (.eqRefl m) inside)).eqSymm)

theorem gb_disjoint_signed (m i j : PTm n) (x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (gb m i) * (ZT.ofNat (gb (monus m i) j) * (x*y)))
      (ZT.ofNat (gb m j) * (ZT.ofNat (gb (monus m j) i) * (y*x))) := by
  ipra_lc (ZT.toZ Γ x * ZT.toZ Γ y) * natEq (gb_disjoint (Γ := Γ) m i j)

/-- Distinguish one of the selected positions. Both sides vanish when i > m. -/
theorem gb_weight_succ (m i : PTm n) :
    Γ ⊢[PRAAx] succ i * gb (succ m) (succ i) ≐ succ m * gb m i := by
  ipra_lc natEq (absorb_succ (Γ := Γ) m i) + 𝔞 (succ m) * natEq (gb_pascal (Γ := Γ) m i)

theorem gb_weight (m : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] i * gb m i ≐ m * gb (pred m) (pred i) := by
  ipra_rcases zero_or_succ m as hz | hm with [hi]
  · have z := gb_above (le_congr (congrSucc hz.eqSymm) (.eqRefl i) hi)
    exact (mul_eq_zero_of_right z).eqTrans (mul_eq_zero_of_left hz).eqSymm
  · have e := Common.pos_of_one_le hi
    exact (congrMul e (congrGb hm e)).eqTrans ((gb_weight_succ _ _).eqTrans
      (congrMul hm.eqSymm (.eqRefl _)))

theorem binom_weight_succ (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] succ i * binom (succ m) (succ i) ≐ succ m * binom m i :=
  (congrMul (.eqRefl _) (gb_eq_binom (Order.succ_le_succ hi)).eqSymm).eqTrans
    ((gb_weight_succ m i).eqTrans (congrMul (.eqRefl _) (gb_eq_binom hi)))

#print axioms gb_eq_binom
#print axioms gb_disjoint_zero
#print axioms gb_disjoint
#print axioms gb_disjoint_signed
#print axioms gb_weight_succ
#print axioms gb_weight
#print axioms binom_weight_succ

end LeanProofs.IPRA.Combinatorics.Vandermonde
