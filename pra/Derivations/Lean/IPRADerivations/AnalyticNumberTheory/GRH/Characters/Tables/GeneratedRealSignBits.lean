import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterDigits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! Compile the signs of generated real character digits using the
actual modular multiplication program. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealSignBits

open_ipra
open RawCharacterVerifier (nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (digitMul_zero_right digitMul_units)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The digit for the identity root supplies a positive coefficient. -/
def positive (d : PTm n) : PTm n := eqb d one

/-- Every other nonzero digit of a generated real packet supplies
a negative coefficient. -/
def negative (d : PTm n) : PTm n := monus (nonzeroT d) (positive d)

ipra_subst positive [subst_eqb,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst negative [nonzeroT,subst_eqb,PTm.subst_monus,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem positive_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] positive x ≐ positive y := Common.congrEqb h (.eqRefl _)

theorem negative_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] negative x ≐ negative y :=
  congrMonus (congrMonus (.eqRefl _) (Common.congrEqb h (.eqRefl _))) (positive_congr h)

private theorem bit_zero {x : PTm n} (h : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] nonzeroT x ≐ zero :=
  (congrMonus (.eqRefl _) (eqb_of_eq h)).eqTrans (monus_self one)

private theorem bit_one {x : PTm n} (h : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] nonzeroT x ≐ one :=
  (congrMonus (.eqRefl _) (eqb_of_ne h)).eqTrans (monus_zero one)

theorem signs_zero {x : PTm n} (h : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] positive x ≐ zero ⋏ negative x ≐ zero := by
  have n1 : Γ ⊢[PRAAx] neg (x ≐ one) := .impI (succ_ne_zero' _ (Prf.hyp0.eqSymm.eqTrans h.wk))
  exact .andI (eqb_of_ne n1) ((congrMonus (bit_zero h) (.eqRefl _)).eqTrans (zero_monus _))

theorem signs_one {x : PTm n} (h : Γ ⊢[PRAAx] x ≐ one) :
    Γ ⊢[PRAAx] positive x ≐ one ⋏ negative x ≐ zero := by
  have n0 : Γ ⊢[PRAAx] neg (x ≐ zero) := .impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0))
  exact .andI (eqb_of_eq h) ((congrMonus (bit_one n0) (eqb_of_eq h)).eqTrans (monus_self one))

theorem signs_negative {x : PTm n} (h0 : Γ ⊢[PRAAx] neg (x ≐ zero)) (h1 : Γ ⊢[PRAAx] neg (x ≐ one)) :
    Γ ⊢[PRAAx] positive x ≐ zero ⋏ negative x ≐ one :=
  .andI (eqb_of_ne h1) ((congrMonus (bit_one h0) (eqb_of_ne h1)).eqTrans (monus_zero _))

theorem signs_complement (x : PTm n) : Γ ⊢[PRAAx] positive x+negative x ≐ nonzeroT x := by
  ipra_rcases eq_or_ne x zero as hx0 | hn0
  · have p := signs_zero hx0
    ipra_rw [p.andE₁, p.andE₂, zero_add, bit_zero hx0]
  · ipra_rcases eq_or_ne x one as hx1 | hn1 with [hn0]
    · have p := signs_one hx1
      ipra_rw [p.andE₁, p.andE₂, add_zero, bit_one hn0]
    · have p := signs_negative hn0 hn1
      ipra_rw [p.andE₁, p.andE₂, zero_add, bit_one hn0]

def signedProduct (H x y : PTm n) : Fm PTm n :=
  (positive (digitMulT H x y) ≐ positive x*positive y+negative x*negative y) ⋏
    (negative (digitMulT H x y) ≐ positive x*negative y+negative x*positive y)

private theorem mul_swap (H x y : PTm n) : Γ ⊢[PRAAx] digitMulT H x y ≐ digitMulT H y x :=
  congrMul (mul_comm _ _)
    (congrAdd (.eqRefl _) (congrAp2 remF (add_comm _ _) (.eqRefl _)))

private theorem signed_swap (H x y : PTm n) (h : Γ ⊢[PRAAx] signedProduct H x y) :
    Γ ⊢[PRAAx] signedProduct H y x :=
  .andI ((positive_congr (mul_swap H y x)).eqTrans (h.andE₁.eqTrans (by ipra_ring)))
    ((negative_congr (mul_swap H y x)).eqTrans (h.andE₂.eqTrans (by ipra_ring)))

private theorem signed_zero (H x y : PTm n) (hx : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] signedProduct H x y := by
  have sx := signs_zero hx
  have sp := signs_zero ((mul_swap H x y).eqTrans (digitMul_zero_right H y x (bit_zero hx)))
  refine .andI ?_ ?_
  · ipra_rw! [sp.andE₁, sx.andE₁, sx.andE₂, zero_mul, zero_mul, add_zero]
  · ipra_rw! [sp.andE₂, sx.andE₁, sx.andE₂, zero_mul, zero_mul, add_zero]

private theorem signed_one (H x y : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hx : Γ ⊢[PRAAx] x ≐ one) (hy : Γ ⊢[PRAAx] neg (y ≐ zero))
    (hyr : Γ ⊢[PRAAx] lt (monus y one) H) :
    Γ ⊢[PRAAx] signedProduct H x y := by
  have nx : Γ ⊢[PRAAx] neg (x ≐ zero) := .impI (succ_ne_zero' _ (hx.wk.eqSymm.eqTrans Prf.hyp0))
  have r : Γ ⊢[PRAAx] rem (monus x one+monus y one) H ≐ monus y one := by
    ipra_rw [hx, monus_self, zero_add, rem_small hH hyr]
  have xy := (digitMul_units H x y (bit_one nx) (bit_one hy)).eqTrans
    ((congrSucc r).eqTrans ((succ_eq_add_one _).eqTrans (eq_monus_one_add_one hy).eqSymm))
  have tags := signs_one hx
  refine .andI ?_ ?_
  · ipra_rw! [positive_congr xy, tags.andE₁, tags.andE₂, one_mul, zero_mul, add_zero]
  · ipra_rw! [negative_congr xy, tags.andE₁, tags.andE₂, one_mul, zero_mul, add_zero]

private theorem signed_half (H x y : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hx0 : Γ ⊢[PRAAx] neg (x ≐ zero)) (hx1 : Γ ⊢[PRAAx] neg (x ≐ one))
    (hy0 : Γ ⊢[PRAAx] neg (y ≐ zero)) (hy1 : Γ ⊢[PRAAx] neg (y ≐ one))
    (hx : Γ ⊢[PRAAx] monus x one+monus x one ≐ H)
    (hy : Γ ⊢[PRAAx] monus y one+monus y one ≐ H) :
    Γ ⊢[PRAAx] signedProduct H x y := by
  let a := monus x one
  let b := monus y one
  have eq : Γ ⊢[PRAAx] a ≐ b := Common.two_mul_cancel
    ((by ipra_ring : Γ ⊢[PRAAx] two*a ≐ a+a).eqTrans
      (hx.eqTrans (hy.eqSymm.eqTrans (by ipra_ring))))
  have sumH : Γ ⊢[PRAAx] a+b ≐ H*one+zero := by
    ipra_rw [← eq, hx]
    ipra_ring
  have rem0 := (div_mod_unique_at hH sumH (Order.zero_lt_of_eq_succ hH)).andE₂
  have out : Γ ⊢[PRAAx] digitMulT H x y ≐ one := by
    ipra_rw [digitMul_units H x y (bit_one hx0) (bit_one hy0), rem0]
  have tagsX := signs_negative hx0 hx1
  have tagsY := signs_negative hy0 hy1
  have tagsOut := signs_one out
  refine .andI ?_ ?_
  · ipra_rw! [tagsOut.andE₁, tagsX.andE₁, tagsX.andE₂, tagsY.andE₁, tagsY.andE₂,
      zero_mul, one_mul, zero_add]
  · ipra_rw! [tagsOut.andE₂, tagsX.andE₁, tagsX.andE₂, tagsY.andE₁, tagsY.andE₂,
      zero_mul, mul_zero, add_zero]

private theorem nonidentity_half (H x : PTm n)
    (h0 : Γ ⊢[PRAAx] neg (x ≐ zero)) (h1 : Γ ⊢[PRAAx] neg (x ≐ one))
    (h : Γ ⊢[PRAAx] monus x one ≐ zero ⋎ monus x one+monus x one ≐ H) :
    Γ ⊢[PRAAx] monus x one+monus x one ≐ H := by
  ipra_rcases h as hz | hh with [h0, h1]
  · exact .botE _ (h1.impE ((eq_monus_one_add_one h0).eqTrans (by ipra_rw [hz, zero_add])))
  · exact hh

/-- Signed multiplication is valid for every pair of digits whose
unit exponents have order at most two. -/
theorem signed_mul (H x y : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (bx : Γ ⊢[PRAAx] lt (monus x one) H) (by' : Γ ⊢[PRAAx] lt (monus y one) H)
    (hx : Γ ⊢[PRAAx] monus x one ≐ zero ⋎ monus x one+monus x one ≐ H)
    (hy : Γ ⊢[PRAAx] monus y one ≐ zero ⋎ monus y one+monus y one ≐ H) :
    Γ ⊢[PRAAx] signedProduct H x y := by
  ipra_rcases eq_or_ne x zero as hx0 | nx0 with [hH, bx, by', hx, hy]
  · exact signed_zero H x y hx0
  · ipra_rcases eq_or_ne y zero as hy0 | ny0 with [hH, bx, by', hx, hy, nx0]
    · exact signed_swap H y x (signed_zero H y x hy0)
    · ipra_rcases eq_or_ne x one as hx1 | nx1 with [hH, bx, by', hx, hy, nx0, ny0]
      · exact signed_one H x y hH hx1 ny0 by'
      · ipra_rcases eq_or_ne y one as hy1 | ny1 with [hH, bx, by', hx, hy, nx0, ny0, nx1]
        · exact signed_swap H y x (signed_one H y x hH hy1 nx0 bx)
        · exact signed_half H x y hH nx0 nx1 ny0 ny1
            (nonidentity_half H x nx0 nx1 hx) (nonidentity_half H y ny0 ny1 hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealSignBits
