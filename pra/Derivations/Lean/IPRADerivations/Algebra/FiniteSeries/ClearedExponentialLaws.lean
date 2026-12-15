import IPRADerivations.Algebra.FiniteSeries.ExponentialDilation
import IPRADerivations.Algebra.FiniteSeries.ExponentialProduct
import IPRADerivations.Algebra.FiniteSeries.WordOrder
import IPRADerivations.Algebra.FiniteSeries.DilationConstants
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.SumConstant

/-! # Constants, scaling and multiplication of degree-cleared exponentials -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_exp_congr (p k F R S X d L m : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] clearedExp p k F R S X d L A m ≐ clearedExp p k F R S X d L B m := by
  ipra_rw [h] using [subst_clearedExp]

theorem cleared_exp_zero [ModularCoefficients] (p k F R S X d L m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] clearedExp p k F R S X d L (jetZero q F N) m ≐ jetUnit q F R S N := by
  intro q N
  refine (cleared_order _ _ _ _ _ _ _ _ _ _ hp hq hF hR (jet_support_zero _ _ _ _ _)
    (jet_vanish_zero _ _ _ _)).eqTrans ?_
  ipra_rw [offset_dilation_zero] using [subst_orderExp]
  exact order_exp_zero _ _ _ _ _ _ _ _ hp hq hF hR

theorem jet_exp_scale_one (p k F R S X d N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] jetExponential p k F R S X d N (jetScale (pw p k) F N one A) m ≐
      jetExponential p k F R S X d N A m := by
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_jetMainData,subst_jetScale,pw]
  refine (jet_main_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_main_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) (jet_power_scale_one _ _ _ _ _ _ _ hq hF hR)

theorem cleared_exp_scale_one (p k F R S X d L A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] clearedExp p k F R S X d L (jetScale (pw p k) F (wordLength d L) one A) m ≐
      clearedExp p k F R S X d L A m := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_wordLength,subst_jetScale,subst_clearedExp,pw]
  refine (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine Prf.eqTrans ?_ (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqSymm
  exact entry_congr (jet_exp_scale_one _ _ _ _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)

theorem cleared_exp_constant [ModularCoefficients] (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (_supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    Γ ⊢[PRAAx] entry (clearedExp p k F R S X d L A (quo d two)) zero ≐
      coeffUnit (pw p k) F R S := by
  have hB := Common.one_le_of_pos (word_block_pos (Γ := Γ) d L)
  have hN : Γ ⊢[PRAAx] lt zero (wordLength d L) := Common.one_le_mul _ _ hB (Common.one_le_succ d)
  refine (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hN).eqTrans ?_
  refine jet_sum_constant _ _ _ _ _ _ _ _ hq hF hR hN ?_ ?_
  · refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    have deg := (quo_zero (Γ := Γ) (wordBlock d L)).eqTrans (add_zero _).eqSymm
    ipra_rw [deg] using [subst_jetMainTerm,subst_entry]
    refine (entry_congr (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR) (.eqRefl _)).eqTrans ?_
    exact (sequence_decode constantBody hN).eqTrans (constant_zero _ _ _)
  · ipra_enter [hi,_hm] with [hN,hB,low] using [subst_jetMainData,subst_jetVanish,
      subst_wordLength,subst_wordBlock,pw,quo]
    refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ low hN
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hB Common.one_le_two) hi)

theorem cleared_exp_product [ModularCoefficients] (p k F R S X d L A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (suppA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hB : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let exp := fun Z => clearedExp p k F R S X d L Z (quo d two)
    Γ ⊢[PRAAx] exp (jetAdd q F N A B) ≐ jetMul q F R S N (exp A) (exp B) := by
  intro q N exp
  have a := cleared_order p k F R S X d L A (quo d two) hp hq hF hR suppA hA
  have b := cleared_order p k F R S X d L B (quo d two) hp hq hF hR suppB hB
  have ab := cleared_order p k F R S X d L (jetAdd q F N A B) (quo d two) hp hq hF hR
    (jet_support_add _ _ _ _ _ _ _ suppA suppB) (jet_vanish_add _ _ _ _ _ _ hA hB)
  refine ab.eqTrans (Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ a b).eqSymm)
  have add := offset_dilation_add q F d L p two A B (le_trans Common.one_le_two hq)
  ipra_rw [add] using [subst_orderExp]
  exact order_exp_product p k F R S X N _ _ (wordBlock d L * two) (quo d two)
    hp hq hF hR (offset_dilation_vanish _ _ _ _ _ _ _ _ hA)
    (offset_dilation_vanish _ _ _ _ _ _ _ _ hB) (word_half_cutoff d L).andE₂

#print axioms cleared_exp_congr
#print axioms cleared_exp_zero
#print axioms jet_exp_scale_one
#print axioms cleared_exp_scale_one
#print axioms cleared_exp_constant
#print axioms cleared_exp_product

end LeanProofs.IPRA.Algebra.FiniteSeries
