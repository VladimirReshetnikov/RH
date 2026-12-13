import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionVisible
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSignedScalar

/-! The stored permutation sign represents the Gaussian Leibniz sign at the full lift precision. -/

set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMetric (qnegative subst_qnegative)
open HeckeColengthResidueDeterminant (signTerm)
open SourceCoefficientReductionSignedScalar (signed signed_one signed_neg signed_congr_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem negative_one_agrees (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (monus (pw p k) one)) (qnegative qone) := by
  have w : Γ ⊢[PRAAx] basisWeight (pw p k) (pairT zero one) ≐ monus (pw p k) one := by
    exact (congrAdd (fst_pair _ _) (congrMul (.eqRefl _) (snd_pair _ _))).eqTrans
      ((zero_add _).eqTrans ((mul_comm _ _).eqTrans (one_mul _)))
  have e : Γ ⊢[PRAAx] signed (fstT (pairT zero one)) (sndT (pairT zero one)) ≐ qnegative qone := by
    refine (signed_congr_parts (fst_pair zero one) (snd_pair zero one)).eqTrans ?_
    refine (signed_neg one zero).eqSymm.eqTrans ?_
    ipra_congr (qnegative (var 0) : PTm 1) with [signed_one] using [subst_qnegative]
  exact q_agree_congr (visible_congr w) e (q_agree_embed hp (basis_agreement p k _ hp))

theorem sign_agrees (p H m u : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qAgrees p (succ H) (visibleNat (signTerm (pw p (succ H)) m u))
      (signPoint m (wordCode m u)) := by
  ipra_cases parity_cases m (wordCode m u) as [even,odd] with [hp]
  · have e : _ ⊢[PRAAx] signTerm (pw p (succ H)) m u ≐ one := sel_zero even
    exact q_agree_congr (visible_congr e.eqSymm)
      (RationalGaussianEmbedding.embed_one.eqTrans (sign_even _ _ even).eqSymm) (q_agree_self _ _ hp)
  · have e : _ ⊢[PRAAx] signTerm (pw p (succ H)) m u ≐ monus (pw p (succ H)) one := sel_one odd
    exact q_agree_congr (visible_congr e.eqSymm)
      (sign_odd _ _ odd).eqSymm (negative_one_agrees p _ hp)

#print axioms negative_one_agrees
#print axioms sign_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
