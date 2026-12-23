import IPRADerivations.Algebra.PolynomialWords.ReducedProduct
import IPRADerivations.Foundations.PowerDigit
import IPRADerivations.Foundations.RuntimeWordAppend
import IPRADerivations.Core.BinderTactics

/-! # Successive prefixes and multiplication modulo a monic polynomial

Appending one coefficient is polynomial addition of a scalar multiple
of a basis vector. This describes the product at every output digit
even when the coefficient modulus is composite. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit power_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append append_bound digit_new digit_before remainder_small)
open HeckeColengthMonicWordMultiplication (reducedWordProduct)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem reduced_word_product_add_right (q N D F A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hD : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] reducedWordProduct q N D F A (padd q N B C) ≐
      padd q N (reducedWordProduct q N D F A B) (reducedWordProduct q N D F A C) := by
  have hp := le_trans Common.one_le_two hq
  exact (rmod_congr_arg (pmul_add_right q N A B C hp)).eqTrans
    (red_add hq hF hD (pmul_lt _ _ _ _ hp) (pmul_lt _ _ _ _ hp))

theorem reduced_word_product_smul_right (q N D F A B c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hD : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] reducedWordProduct q N D F A (psmul q N c B) ≐
      psmul q N c (reducedWordProduct q N D F A B) := by
  have hp := le_trans Common.one_le_two hq
  have reorder : Γ ⊢[PRAAx] pmul q N A (psmul q N c B) ≐ psmul q N c (pmul q N A B) :=
    (pmul_comm q N A (psmul q N c B) hp).eqTrans
      ((pmul_psmul_left q N hp c B A).eqTrans
        (four_congr smulProg (.eqRefl q) (.eqRefl N) (.eqRefl c) (pmul_comm q N B A hp)))
  exact (rmod_congr_arg reorder).eqTrans (red_smul hq hF hD c (pmul_lt _ _ _ _ hp))

private theorem append_as_polynomial_sum (q N i A c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i N)
    (hA : Γ ⊢[PRAAx] lt A (pw q i)) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] padd q N A (psmul q N c (pw q i)) ≐ append q i A c := by
  have hp := le_trans Common.one_le_two hq
  have hFit := append_bound q i A c hA hc
  refine word_ext hp (padd_lt _ _ _ _ hp) (lt_of_lt_of_le hFit (pw_le_pw_exp hp hi)) ?_
  have shiftAppend : Syn.shift (append q i A c) =
      append (Syn.shift q) (Syn.shift i) (Syn.shift A) (Syn.shift c) := by
    simp only [append, Syn.shift, PTm.subst_add, PTm.subst_mul, pw, subst_ap2]
  simp only [padd, psmul, shift_four, shiftAppend, shf_pw]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let N' := Syn.shift N
  let i' := Syn.shift i
  let A' := Syn.shift A
  let c' := Syn.shift c
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le two q' := (shift_two_le hq).wk
  have hp' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hp).wk
  have hA' : Δ ⊢[PRAAx] lt A' (pw q' i') := (shift_lt_pw hA).wk
  have hc' : Δ ⊢[PRAAx] lt c' q' := (Order.shift_lt hc).wk
  have fit' : Δ ⊢[PRAAx] lt (append q' i' A' c') (pw q' (succ i')) :=
    append_bound q' i' A' c' hA' hc'
  have hJ : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have scale : Δ ⊢[PRAAx] coef q' (psmul q' N' c' (pw q' i')) j ≐ rem (c' * eqb j i') q' :=
    (psmul_coef q' N' c' (pw q' i') hp' hJ).eqTrans
      (congrAp2 remF (congrMul (.eqRefl c') (power_digit q' i' j hq')) (.eqRefl q'))
  refine (padd_coef q' N' A' (psmul q' N' c' (pw q' i')) hp' hJ).eqTrans
    ((congrAp2 remF (congrAdd (.eqRefl _) scale) (.eqRefl q')).eqTrans ?_)
  have pos := Common.pos_of_one_le hp'
  refine .orE (lt_or_le j i') ?_ ?_
  · ipra_branch hlt with [pos, hp']
    have hzero := (congrAp2 remF (mul_eq_zero_of_right (a := c') (eqb_zero_of_lt hlt)) (.eqRefl q')).eqTrans (rem_zero q')
    exact (congrAp2 remF ((congrAdd (.eqRefl _) hzero).eqTrans (add_zero _)) (.eqRefl q')).eqTrans
      ((Division.rem_idempotent pos).eqTrans (digit_before q' i' A' c' j hp' hlt).eqSymm)
  · ipra_branch hle with [hp', hA', fit', hc']
    refine .orE (lt_or_eq_of_le hle) ?_ ?_
    · ipra_branch hgt with [hp', hA', fit']
      have atZero := coef_high_zero hp' hA' (le_of_lt hgt)
      have apart := (congrAp2 remF (mul_eq_zero_of_right (a := c') (eqb_zero_of_gt hgt)) (.eqRefl q')).eqTrans (rem_zero q')
      exact (congrAp2 remF ((congrAdd atZero apart).eqTrans (zero_add zero)) (.eqRefl q')).eqTrans
        ((rem_zero q').eqTrans (coef_high_zero hp' fit' hgt).eqSymm)
    · ipra_branch same with [hp', hA', hc', hle]
      have atZero := coef_high_zero hp' hA' hle
      have value := (congrAp2 remF ((congrMul (.eqRefl c') (eqb_of_eq same.eqSymm)).eqTrans
        (by ipra_ring)) (.eqRefl q')).eqTrans (remainder_small q' c' hp' hc')
      have appendDigit := (coef_congr (.eqRefl q') (.eqRefl _) same.eqSymm).eqTrans
        (digit_new q' i' A' c' hp' hA' hc')
      exact (congrAp2 remF ((congrAdd atZero value).eqTrans (zero_add c')) (.eqRefl q')).eqTrans
        ((remainder_small q' c' hp' hc').eqTrans appendDigit.eqSymm)

/-- Extending a radix prefix by one place is exact polynomial addition
of the old prefix and the newly read scalar basis power. -/
theorem prefix_succ_as_polynomial_sum (q N A i : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem A (pw q (succ i)) ≐
      padd q N (rem A (pw q i)) (psmul q N (digit q A i) (pw q i)) := by
  let U := pw q i
  let c := digit q A i
  let R := rem A U
  have hp := le_trans Common.one_le_two hq
  have hU := Common.pos_of_one_le (pw_one_le hp i)
  have hq' := Common.pos_of_one_le hp
  have exchange : Γ ⊢[PRAAx] U*c+R ≐ append q i R c :=
    (congrAdd (mul_comm U c) (.eqRefl R)).eqTrans (add_comm (c*U) R)
  have appendEq : Γ ⊢[PRAAx] rem A (pw q (succ i)) ≐ append q i R c :=
    (congrAp2 remF (.eqRefl A) (pw_succ q i)).eqTrans
      ((Division.div_mod_mul (x := A) hU hq').andE₂.eqTrans exchange)
  exact appendEq.eqTrans
    (append_as_polynomial_sum q N i R c hq hi (rem_pw_lt hp) (rem_lt _ _ hp)).eqSymm

theorem reduced_product_prefix_succ (q N D F A B i j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hD : Γ ⊢[PRAAx] le D N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef q (reducedWordProduct q N D F A (rem B (pw q (succ i)))) j ≐
      rem (coef q (reducedWordProduct q N D F A (rem B (pw q i))) j +
        rem (coef q B i * coef q (reducedWordProduct q N D F A (xw q i)) j) q) q := by
  have hp := le_trans Common.one_le_two hq
  have basis : Γ ⊢[PRAAx] xw q i ≐ pw q i := (zero_add _).eqTrans (IPRA.one_mul _)
  have expand := (prefix_succ_as_polynomial_sum q N B i hq hi).eqTrans
    (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) basis.eqSymm))
  have prod := (rmod_congr_arg (four_congr mulProg (.eqRefl q) (.eqRefl N)
    (.eqRefl A) expand)).eqTrans (reduced_word_product_add_right _ _ _ _ _ _ _ hq hF hD)
  refine (coef_congr (.eqRefl q) prod (.eqRefl j)).eqTrans ((padd_coef _ _ _ _ hp hj).eqTrans ?_)
  have scale := reduced_word_product_smul_right q N D F A (xw q i) (coef q B i) hq hF hD
  exact congrAp2 remF (congrAdd (.eqRefl _) ((coef_congr (.eqRefl _) scale (.eqRefl _)).eqTrans
    (psmul_coef _ _ _ _ hp hj))) (.eqRefl _)

#print axioms prefix_succ_as_polynomial_sum
#print axioms reduced_product_prefix_succ

end LeanProofs.IPRA.Algebra.PolynomialWords
