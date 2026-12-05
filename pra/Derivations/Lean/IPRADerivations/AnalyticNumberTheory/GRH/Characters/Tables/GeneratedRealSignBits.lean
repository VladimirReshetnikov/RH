import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterDigits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection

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
  refine .orE (eq_or_ne x zero) ?_ ?_
  · have p := signs_zero (Γ := (x ≐ zero) :: Γ) Prf.hyp0
    exact ((congrAdd p.andE₁ p.andE₂).eqTrans (zero_add _)).eqTrans (bit_zero Prf.hyp0).eqSymm
  · let Δ := neg (x ≐ zero) :: Γ
    have n0 : Δ ⊢[PRAAx] neg (x ≐ zero) := Prf.hyp0
    refine .orE (eq_or_ne x one) ?_ ?_
    · have p := signs_one (Γ := (x ≐ one) :: Δ) Prf.hyp0
      exact ((congrAdd p.andE₁ p.andE₂).eqTrans (add_zero _)).eqTrans (bit_one n0.wk).eqSymm
    · have p := signs_negative n0.wk Prf.hyp0
      exact ((congrAdd p.andE₁ p.andE₂).eqTrans (zero_add _)).eqTrans (bit_one n0.wk).eqSymm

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
  refine .andI (sp.andE₁.eqTrans ?_) (sp.andE₂.eqTrans ?_)
  · exact ((congrAdd (congrMul sx.andE₁ (.eqRefl _)) (congrMul sx.andE₂ (.eqRefl _))).eqTrans (by ipra_ring)).eqSymm
  · exact ((congrAdd (congrMul sx.andE₁ (.eqRefl _)) (congrMul sx.andE₂ (.eqRefl _))).eqTrans (by ipra_ring)).eqSymm

private theorem signed_one (H x y : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hx : Γ ⊢[PRAAx] x ≐ one) (hy : Γ ⊢[PRAAx] neg (y ≐ zero))
    (hyr : Γ ⊢[PRAAx] lt (monus y one) H) :
    Γ ⊢[PRAAx] signedProduct H x y := by
  have nx : Γ ⊢[PRAAx] neg (x ≐ zero) := .impI (succ_ne_zero' _ (hx.wk.eqSymm.eqTrans Prf.hyp0))
  have ex := (congrMonus hx (.eqRefl one)).eqTrans (monus_self one)
  have er := (congrAdd ex (.eqRefl _)).eqTrans (zero_add (monus y one))
  have r := (congrAp2 remF er (.eqRefl _)).eqTrans (rem_small hH hyr)
  have xy := (digitMul_units H x y (bit_one nx) (bit_one hy)).eqTrans
    ((congrSucc r).eqTrans ((succ_eq_add_one _).eqTrans (eq_monus_one_add_one hy).eqSymm))
  have tags := signs_one hx
  refine .andI ((positive_congr xy).eqTrans ?_) ((negative_congr xy).eqTrans ?_)
  · exact ((congrAdd (congrMul tags.andE₁ (.eqRefl _)) (congrMul tags.andE₂ (.eqRefl _))).eqTrans (by ipra_ring)).eqSymm
  · exact ((congrAdd (congrMul tags.andE₁ (.eqRefl _)) (congrMul tags.andE₂ (.eqRefl _))).eqTrans (by ipra_ring)).eqSymm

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
  have sum : Γ ⊢[PRAAx] a+b ≐ H := (congrAdd (.eqRefl a) eq.eqSymm).eqTrans hx
  have rem0 : Γ ⊢[PRAAx] rem (a+b) H ≐ zero :=
    (div_mod_unique_at hH (sum.eqTrans (by ipra_ring : Γ ⊢[PRAAx] H ≐ H*one+zero))
      (Order.zero_lt_of_eq_succ hH)).andE₂
  have out : Γ ⊢[PRAAx] digitMulT H x y ≐ one :=
    (digitMul_units H x y (bit_one hx0) (bit_one hy0)).eqTrans (congrSucc rem0)
  have tagsX := signs_negative hx0 hx1
  have tagsY := signs_negative hy0 hy1
  have tagsOut := signs_one out
  refine .andI (tagsOut.andE₁.eqTrans ?_) (tagsOut.andE₂.eqTrans ?_)
  · exact ((congrAdd (congrMul tagsX.andE₁ tagsY.andE₁) (congrMul tagsX.andE₂ tagsY.andE₂)).eqTrans
      (by ipra_ring)).eqSymm
  · exact ((congrAdd (congrMul tagsX.andE₁ tagsY.andE₂) (congrMul tagsX.andE₂ tagsY.andE₁)).eqTrans
      (by ipra_ring)).eqSymm

private theorem nonidentity_half (H x : PTm n)
    (h0 : Γ ⊢[PRAAx] neg (x ≐ zero)) (h1 : Γ ⊢[PRAAx] neg (x ≐ one))
    (h : Γ ⊢[PRAAx] monus x one ≐ zero ⋎ monus x one+monus x one ≐ H) :
    Γ ⊢[PRAAx] monus x one+monus x one ≐ H := by
  refine .orE h ?_ Prf.hyp0
  exact .botE _ (.impE h1.wk ((eq_monus_one_add_one h0.wk).eqTrans
    ((congrAdd Prf.hyp0 (.eqRefl one)).eqTrans (zero_add one))))

/-- Signed multiplication is valid for every pair of digits whose
unit exponents have order at most two. -/
theorem signed_mul (H x y : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (bx : Γ ⊢[PRAAx] lt (monus x one) H) (by' : Γ ⊢[PRAAx] lt (monus y one) H)
    (hx : Γ ⊢[PRAAx] monus x one ≐ zero ⋎ monus x one+monus x one ≐ H)
    (hy : Γ ⊢[PRAAx] monus y one ≐ zero ⋎ monus y one+monus y one ≐ H) :
    Γ ⊢[PRAAx] signedProduct H x y := by
  refine .orE (eq_or_ne x zero) (signed_zero H x y Prf.hyp0) ?_
  let Δ₁ := neg (x ≐ zero) :: Γ
  have x0 : Δ₁ ⊢[PRAAx] neg (x ≐ zero) := Prf.hyp0
  refine .orE (eq_or_ne (Γ := Δ₁) y zero) (signed_swap H y x (signed_zero H y x Prf.hyp0)) ?_
  let Δ₂ := neg (y ≐ zero) :: Δ₁
  have y0 : Δ₂ ⊢[PRAAx] neg (y ≐ zero) := Prf.hyp0
  refine .orE (eq_or_ne (Γ := Δ₂) x one) (signed_one H x y hH.wk.wk.wk Prf.hyp0 y0.wk by'.wk.wk.wk) ?_
  let Δ₃ := neg (x ≐ one) :: Δ₂
  have x1 : Δ₃ ⊢[PRAAx] neg (x ≐ one) := Prf.hyp0
  refine .orE (eq_or_ne (Γ := Δ₃) y one)
    (signed_swap H y x (signed_one H y x hH.wk.wk.wk.wk Prf.hyp0 x0.wk.wk.wk bx.wk.wk.wk.wk)) ?_
  let Δ₄ := neg (y ≐ one) :: Δ₃
  have y1 : Δ₄ ⊢[PRAAx] neg (y ≐ one) := Prf.hyp0
  exact signed_half H x y hH.wk.wk.wk.wk x0.wk.wk.wk x1.wk y0.wk.wk y1
    (nonidentity_half H x x0.wk.wk.wk x1.wk hx.wk.wk.wk.wk)
    (nonidentity_half H y y0.wk.wk y1 hy.wk.wk.wk.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealSignBits
