import IPRADerivations.Algebra.FiniteSeries.TwistOrbit

/-! # Propagate one integral twist relation

Writing D for dilation and T for the twist, A = T(A) D(W) turns
A = Q D(C) into A = T(Q) D(T(C) W). The proof needs no cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_next (q F R S d L z s p A W Q C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) W)
    (hQ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Q)
    (hC : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) C)
    (step : Γ ⊢[PRAAx] A ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s A) (wordDilation q F d L p W))
    (row : Γ ⊢[PRAAx] A ≐ jetMul q F R S (wordLength d L) Q (wordDilation q F d L p C)) :
    let mul := jetMul q F R S (wordLength d L)
    let T := wordTwist q F R S d L z s
    Γ ⊢[PRAAx] A ≐ mul (T Q) (wordDilation q F d L p (mul (T C) W)) := by
  refine step.eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (word_twist_congr _ _ _ _ _ _ _ _ row) (.eqRefl _)).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (word_twist_mul _ _ _ _ _ _ _ _ _ _
    hq hF hR hQ (degree_weights_support _ _ _ _ _ _ _ hC)) (.eqRefl _)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_)
  refine (jet_mul_congr _ _ _ _ _ (word_twist_dilation _ _ _ _ _ _ _ _ _ _ hq hF hR hC)
    (.eqRefl _)).eqTrans ?_
  exact (word_dilation_mul _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
    (word_twist_support _ _ _ _ _ _ _ _ _ hC) hW).eqSymm

theorem twist_with_fixed_factor (q F R S d L z s p A W B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (step : Γ ⊢[PRAAx] A ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s A) (wordDilation q F d L p W))
    (inv : Γ ⊢[PRAAx] wordTwist q F R S d L z s B ≐ B) :
    let Y := jetMul q F R S (wordLength d L) A B
    Γ ⊢[PRAAx] Y ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s Y) (wordDilation q F d L p W) := by
  refine (jet_mul_congr _ _ _ _ _ step (.eqRefl _)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _))
  exact (jet_mul_congr _ _ _ _ _ (.eqRefl _) inv.eqSymm).eqTrans
    (word_twist_mul _ _ _ _ _ _ _ _ _ _ hq hF hR hA hB).eqSymm

#print axioms twist_next
#print axioms twist_with_fixed_factor

end LeanProofs.IPRA.Algebra.FiniteSeries
