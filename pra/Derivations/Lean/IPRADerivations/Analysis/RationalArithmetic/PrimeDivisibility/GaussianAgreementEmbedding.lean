import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # The real-axis embedding preserves and reflects congruence -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalGaussianEmbedding (embed embed_zero embed_add embed_negative)
open RationalGaussianRealPart (embed_congr)
open RationalArithmetic (add negative add_guard recode_guard)
open RationalNormalForm (normalize_fixed_point denominator_positive)
open RationalDeterminantPrimeIntegral (integral)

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

theorem scalar_roundtrip (q : PTm n) :
    Γ ⊢[PRAAx] embed (fstT (embed q)) ≐ embed q :=
  (embed_congr (fst_pair _ _)).eqTrans
    (congrPairT (normalize_fixed_point _ (recode_guard q)) (.eqRefl _))

theorem scalar_roundtrip_of_eq {t q : PTm n} (h : Γ ⊢[PRAAx] t ≐ embed q) :
    Γ ⊢[PRAAx] embed (fstT t) ≐ t :=
  (embed_congr (congrFst h)).eqTrans ((scalar_roundtrip q).eqTrans h.eqSymm)

theorem agree_chain {p k a b c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) (g : Γ ⊢[PRAAx] agreesAt p k b c) :
    Γ ⊢[PRAAx] agreesAt p k a c :=
  agrees_of_q_embed (q_agree_trans hp (q_agree_embed hp h) (q_agree_embed hp g))

#print axioms scalar_roundtrip
#print axioms scalar_roundtrip_of_eq
#print axioms agree_chain

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
