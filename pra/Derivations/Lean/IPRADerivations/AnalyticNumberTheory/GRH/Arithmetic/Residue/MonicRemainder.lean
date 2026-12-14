import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.BinomialReduction
import IPRADerivations.Core.InductTactics

/-! # The defining relation of a monic packet

The modulus is X^D + R. The degree-D monomial therefore has
remainder −R, with negation taken coefficient by coefficient.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_lower (q D R N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hN : Γ ⊢[PRAAx] lt D N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coef q (padd q N (fullWord q D R) (pneg q N R)) i ≐ coef q (xw q D) i := by
  have pos := le_trans Common.one_le_two hq
  refine (padd_coef _ _ _ _ pos hi).eqTrans ?_
  ipra_cases (lt_or_le i D) as [lo,high] with [hq,hR,hN,hi,pos]
  · have low := (full_coef_below (D := R) pos lo).eqTrans (monic_coef pos lo)
    refine (congrAp2 remF (congrAdd low (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    refine (padd_coef _ _ _ _ pos hi).eqSymm.eqTrans ?_
    exact (coef_congr (.eqRefl _) (padd_neg _ _ pos R) (.eqRefl _)).eqTrans
      ((coef_zero_word pos i).eqTrans (xw_coef_below pos lo).eqSymm)
  · have nil := coef_high_zero pos (pneg_low pos hR (le_of_lt hN)) high
    refine (congrAp2 remF (add_eq_of_right_zero nil) (.eqRefl _)).eqTrans ?_
    refine (rem_rem' _ (Common.pos_of_one_le pos)).eqTrans ?_
    have z := zero_lt_pw pos D
    ipra_cases (lt_or_eq_of_le high) as [above,top] with [hq,hR,z]
    · exact (full_above hq hR above).eqTrans (full_above hq z above).eqSymm
    · exact (coef_congr (.eqRefl _) (.eqRefl _) top.eqSymm).eqTrans
        ((full_top hq hR).eqTrans ((full_top hq z).eqSymm.eqTrans
          (coef_congr (.eqRefl _) (.eqRefl _) top)))

theorem monic_remainder (q D K R : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] remAt q D K R (pw q D) K ≐ pneg q (D+K) R := by
  have pos := le_trans Common.one_le_two hq
  have hN : Γ ⊢[PRAAx] lt D (D+K) := lt_congr (add_zero D) (.eqRefl _) (add_lt_left D hK)
  have hX := full_lt_width hq (zero_lt_pw pos D) hN
  have hx : Γ ⊢[PRAAx] xw q D ≐ pw q D := (zero_add _).eqTrans (one_mul _)
  refine rem_eq_of_split q D K R _ one _ hq hR (lt_congr hx (.eqRefl _) hX)
    (lt_of_lt_of_le hq (le_base_pw hK)) (pneg_low pos hR (le_add_right D K)) ?_
  have mul := pmul_one_left q (D+K) _ hq (full_lt_width hq hR hN)
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) mul).eqTrans ?_
  refine (padd_comm _ _ pos _ _).eqTrans (Prf.eqTrans ?_ hx)
  refine word_ext pos (padd_lt _ _ _ _ pos) hX ?_
  simp only [shf_padd,shf_pneg,shf_fullWord,shf_zero]
  exact cancel_lower _ _ _ _ _ (shift_two_le hq).wk (shift_lt_pw hR).wk (Order.shift_lt hN).wk .hyp0

#print axioms monic_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection
