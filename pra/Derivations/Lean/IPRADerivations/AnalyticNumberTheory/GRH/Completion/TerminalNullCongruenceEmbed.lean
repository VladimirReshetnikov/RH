import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCongruenceBasic

/-! The real-axis embedding preserves integral inputs and preserves and
reflects congruence. The scalar difference is normalized by addition. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qzero qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qnegative qsub subst_qnegative subst_qsub)
open SpreadCodedPAdicIntegrality (qDivisible qIntegral subst_qDivisible subst_qIntegral
  qDivisible_QF qIntegral_QF qDivisible_congr qIntegral_congr qDivisible_congr_exp
  qDivisible_qzero qDivisible_qadd qDivisible_qmul qDivisible_qnegative qDivisible_mono)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalGaussianEmbedding (embed embed_zero embed_add embed_negative)
open RationalArithmetic (add negative add_guard)
open RationalNormalForm (normalize_fixed_point denominator_positive)
open RationalDeterminantPrimeIntegral (integral)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr sDivisible_normalize sDivisible_zero_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem q_divisible_embed {p k a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] sDivisible p k a) : Γ ⊢[PRAAx] qDivisible p k (embed a) := by
  have hz := qDivisible_congr p k embed_zero.eqSymm (qDivisible_qzero p k hp)
  have real := sDivisible_normalize hp (denominator_positive a) h.andE₁ h.andE₂
  exact .andI (sDivisible_congr p k (fst_pair _ _).eqSymm real)
    (sDivisible_congr p k ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm) hz.andE₂)

theorem q_integral_embed {p a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integral p a) : Γ ⊢[PRAAx] qIntegral p (embed a) :=
  q_divisible_embed hp (sDivisible_zero_exp h)

theorem q_sub_embed (a b : PTm n) :
    Γ ⊢[PRAAx] embed (add a (negative b)) ≐ qsub (embed a) (embed b) :=
  (embed_add a (negative b)).eqTrans (qadd_congr (.eqRefl _) (embed_negative b))

theorem q_agree_embed {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) : Γ ⊢[PRAAx] qAgrees p k (embed a) (embed b) :=
  qDivisible_congr p k (q_sub_embed a b) (q_divisible_embed hp h)

theorem agrees_of_q_embed {p k a b : PTm n}
    (h : Γ ⊢[PRAAx] qAgrees p k (embed a) (embed b)) : Γ ⊢[PRAAx] agreesAt p k a b := by
  have diff := qDivisible_congr p k (q_sub_embed a b).eqSymm h
  exact sDivisible_congr p k ((fst_pair _ _).eqTrans
    (normalize_fixed_point _ (add_guard a (negative b)))) diff.andE₁

#print axioms q_divisible_embed
#print axioms q_integral_embed
#print axioms q_sub_embed
#print axioms q_agree_embed
#print axioms agrees_of_q_embed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
