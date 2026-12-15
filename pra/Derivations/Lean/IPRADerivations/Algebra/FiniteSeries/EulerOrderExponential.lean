import IPRADerivations.Algebra.FiniteSeries.ExponentialOrder
import IPRADerivations.Algebra.FiniteSeries.EulerActions
import IPRADerivations.Algebra.FiniteSeries.EulerPower
import IPRADerivations.Combinatorics.BinomialOne
import IPRADerivations.Algebra.FiniteSeries.ExponentialProduct
import IPRADerivations.Algebra.FiniteSeries.EulerSums
import IPRADerivations.Algebra.FiniteSeries.LogEuler
import IPRADerivations.Algebra.FiniteSeries.Rectangle

/-! # Euler derivative of the order exponential

Split off the term of order one by the exponential product law.
The extra summand vanishes at the truncation boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def orderDerivative (p k F R S X d L A : PTm n) :=
  jetPiece p k F R S X (one+one) (wordLength d L) one (wordEuler (pw p k) F d L A)
omit [Coefficients] in
ipra_subst orderDerivative [subst_jetPiece,subst_wordLength,subst_wordEuler,pw]

theorem euler_jet_piece (p k F R S X d L i A : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F) :
    let D := wordEuler (pw p k) F d L
    let J := jetPiece p k F R S X (i+i) (wordLength d L) i
    Γ ⊢[PRAAx] D (J A) ≐ J (D A) :=
  (word_euler_scale _ _ _ _ _ _ hq).eqTrans
    (jet_scale_congr _ _ _ (.eqRefl _) (word_euler_act _ _ _ _ _ _ _ _ hq hF))

variable [ModularCoefficients]

theorem euler_main_step (p k F R S X d L A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetMainTerm p k F R S X (succ i + succ i) N A (succ i)) ≐
      jetMul q F R S N (jetMainTerm p k F R S X (i+i) N A i) (orderDerivative p k F R S X d L A) := by
  have pos := le_trans Common.one_le_two hq
  have b := binom_one (succ i) (Γ := Γ) (Common.one_le_succ _)
  have e := (succ_eq_add_one (Γ := Γ) i).eqTrans (add_comm _ _)
  refine (euler_jet_piece _ _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_comm _ _ _ _ _ _ _ pos hF)
  refine Prf.eqTrans ?_ (jet_piece_product p k F R S X _ _ _ (succ i) one i hp hq hF hR e)
  refine jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) ?_
  exact (word_euler_power_succ _ _ _ _ _ _ _ _ hq hF hR supp).eqTrans
    (jet_scale_congr _ _ _ b.eqSymm (jet_mul_comm _ _ _ _ _ _ _ pos hF))

theorem euler_order_steps (p k F R S X d L A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A) :
    let N := wordLength d L
    let x := jetMainData p k F R S X zero N A
    Γ ⊢[PRAAx] eulerSteps orderExpBody orderExpBody (pw p k) F R S d L x x
      (orderDerivative p k F R S X d L A) m := by
  dsimp only
  unfold eulerSteps
  ipra_enter [_hi] with [hp,hq,hF,hR,supp] using [subst_prime,subst_wordLength,subst_jetSupport,
    subst_jetMainData,subst_orderDerivative,pw]
  refine (word_euler_congr _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (euler_main_step _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp).eqTrans
    (jet_mul_congr _ _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem log_euler_order_exp (p k F R S X d L A a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A a)
    (cut : Γ ⊢[PRAAx] le (wordLength d L) (a * succ m)) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] logEuler q F R S d L (orderExp p k F R S X N A m)
      (orderDerivative p k F R S X d L A) := by
  have pos := le_trans Common.one_le_two hq
  refine word_euler_sum _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
    (euler_order_steps _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp) ?_
  · refine (word_euler_congr _ _ _ _ ((order_exp_at _ _ _ _ _ _ _ _ _).eqTrans
      (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR))).eqTrans ?_
    exact word_euler_unit _ _ _ _ _ _ pos
  · refine (jet_mul_congr _ _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine jet_vanish_zero_mul _ _ _ _ _ _ _ _ _ ?_ ?_ (le_congr (.eqRefl _) (mul_succ _ _) cut)
    · exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _
        (jet_vanish_power _ _ _ _ _ _ _ _ low))
    · exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _
        (word_euler_vanish _ _ _ _ _ _ low))

#print axioms euler_jet_piece
#print axioms euler_main_step
#print axioms euler_order_steps
#print axioms log_euler_order_exp

end LeanProofs.IPRA.Algebra.FiniteSeries
