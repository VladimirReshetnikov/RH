import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionMask

/-! Read real codes and transport rational agreement through integral factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalGaussianRealPart (embed_congr)
open RationalGaussianEmbedding (embed_zero scalarZero)
open RationalArithmetic (recode recode_guard multiply subst_multiply)
open RationalNormalForm (normalize_fixed_point)
open RationalAlgebra (multiply_add multiply_negative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open SpreadCodedPAdicIntegrality (sDivisible_congr sDivisible_multiply sDivisible_congr_exp)
open RationalSupMetric (denominatorOf)
open RationalFiniteFubini (column)
open GaussianRationalFubini (columnBody column_entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_roundtrip (q : PTm n) :
    Γ ⊢[PRAAx] embed (fstT (embed q)) ≐ embed q :=
  (embed_congr (fst_pair _ _)).eqTrans
    (congrPairT (normalize_fixed_point _ (recode_guard q)) (.eqRefl _))

theorem scalar_roundtrip_of_eq {t q : PTm n} (h : Γ ⊢[PRAAx] t ≐ embed q) :
    Γ ⊢[PRAAx] embed (fstT t) ≐ t :=
  (embed_congr (congrFst h)).eqTrans ((scalar_roundtrip q).eqTrans h.eqSymm)

theorem agree_integral_factor {p k a b c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p c) (h : Γ ⊢[PRAAx] agreesAt p k a b) :
    Γ ⊢[PRAAx] agreesAt p k (multiply c a) (multiply c b) :=
  sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans
    (RationalAlgebra.add_congr (.eqRefl _) (multiply_negative _ _)))
    (sDivisible_congr_exp _ _ (zero_add k)
      (sDivisible_multiply hp (sDivisible_zero_exp hc) h))

theorem agree_chain {p k a b c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) (g : Γ ⊢[PRAAx] agreesAt p k b c) :
    Γ ⊢[PRAAx] agreesAt p k a c :=
  agrees_of_q_embed (q_agree_trans hp (q_agree_embed hp h) (q_agree_embed hp g))

#print axioms scalar_roundtrip
#print axioms scalar_roundtrip_of_eq
#print axioms agree_integral_factor
#print axioms agree_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
