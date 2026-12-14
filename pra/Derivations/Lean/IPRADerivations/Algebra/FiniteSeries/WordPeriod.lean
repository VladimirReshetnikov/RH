import IPRADerivations.Algebra.FiniteSeries.WordHead
import IPRADerivations.Algebra.FiniteSeries.CoprimePower

/-! # A period controlled by total degree

The first block has only one valid address. For a supported series
with constant coefficient one the tail starts a whole block later.
Thus the modulus exponent need not depend on the number of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_tail_order (q F d L A : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetVanish q F N (cutBelow q F N A one) (wordBlock d L) := by
  dsimp only
  unfold jetVanish
  ipra_enter [hi,low] with [supp] using [subst_wordLength,subst_wordBlock,subst_cutBelow,subst_jetSupport]
  ipra_scope i sh Δ shifting [d,L]
  ipra_cases (zero_or_succ i) as [z,s] with [hi,low,supp]
  · have live := lt_congr z.eqSymm (.eqRefl _) (le_refl one)
    exact jet_vanish_at _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _) hi live
  · refine (cut_below_keep _ _ _ _ _ _ hi (Common.one_le_of_pos s)).eqTrans ?_
    refine jet_support_at _ _ _ _ _ _ _ supp hi (.impI ?_)
    have hit := word_mask_head d' L' i low.wk Prf.hyp0
    exact succ_ne_zero' _ (s.wk.eqSymm.eqTrans hit)

theorem word_unit_below (q F R S d L A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] unitBelow q F R S (wordLength d L) A (wordBlock d L) :=
  unit_below_of_tail _ _ _ _ _ _ _ _ hq (Common.one_le_of_pos (word_block_pos _ _))
    (unit_below_initial _ _ _ _ _ _ hq fixed init) (word_tail_order _ _ _ _ _ supp)

variable [ModularCoefficients]

theorem word_modulus_period (q F R S d L A t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (cut : Γ ⊢[PRAAx] lt d (pw two t)) :
    Γ ⊢[PRAAx] jetPower q F R S (wordLength d L) A (pw q t) ≐ jetUnit q F R S (wordLength d L) :=
  unit_below_full _ _ _ _ _ _ _ hq hF hR
    (jet_order_from_tail _ _ _ _ _ _ _ _ hq hF hR fixed (Common.one_le_of_pos (word_block_pos d L))
      (word_unit_below _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) supp fixed init))
    (mul_le_mul_left _ cut)

theorem word_coprime_root (p k F R S d L A m t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ht : Γ ⊢[PRAAx] le one t) (cut : Γ ⊢[PRAAx] lt d (pw two t)) (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S) :
    let P := jetPower (pw p k) F R S (wordLength d L)
    Γ ⊢[PRAAx] P (P A m) (recoveryExponent p k t m) ≐ A := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  exact jet_recover_from_period _ _ _ _ _ _ _ _ _ _ hq hF hR fixed
    (recovery_exponent _ _ _ _ hp hk ht hm)
    (word_modulus_period _ _ _ _ _ _ _ _ hq hF hR supp fixed init cut)

#print axioms word_tail_order
#print axioms word_unit_below
#print axioms word_modulus_period
#print axioms word_coprime_root

end LeanProofs.IPRA.Algebra.FiniteSeries
