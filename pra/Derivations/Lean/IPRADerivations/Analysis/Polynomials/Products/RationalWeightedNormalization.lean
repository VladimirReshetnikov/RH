import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedLocal
import IPRADerivations.Core.EvalTactics

/-! # Local weights on normalized and padded coefficient lists

Recoding an entry preserves its product with any rational weight. Left
padding copies the entries after a prefix of zeros. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length sequence_congr_bounded)
open RationalArithmetic (recode guard_congr recode_guard)
open RationalDivision (multiply_recode_right)
open RationalNormalForm (normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalPolynomialBuffersGaussianEmbedding

def canonicalBody : PTm 2 := recode (entry (var 1) (var 0))
def normalized (F m : PTm n) := sequence canonicalBody m F
ipra_subst normalized

theorem normalized_at (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (normalized F m) i ≐ recode (entry F i) := by
  refine (sequence_decode canonicalBody (x := F) hi).eqTrans ?_
  ipra_eval [canonicalBody]

theorem normalized_idempotent (F m : PTm n) :
    Γ ⊢[PRAAx] normalized (normalized F m) m ≐ normalized F m := by
  apply sequence_congr_bounded
  ipra_enter [hi] using [subst_normalized]
  ipra_scope i sh Δ shifting [F,m]
  have e := normalized_at F' m' i hi
  refine (sequence_decode canonicalBody hi).eqSymm.eqTrans
    ((normalized_at _ _ _ hi).eqTrans (Prf.eqTrans ?_ (sequence_decode canonicalBody hi)))
  exact normalize_fixed_point _ (guard_congr e (recode_guard _))

#print axioms normalized_idempotent

end RationalPolynomialBuffersGaussianEmbedding

namespace RationalWeightedLocal

open RationalPolynomialBuffersGaussianEmbedding (normalized subst_normalized normalized_at
  leftPad subst_leftPad pad_lookup pad_coefficient_before pad_coefficient_after pad_tail_range)

variable {p a F m : PTm n}

theorem normalized_coefficients (src : Γ ⊢[PRAAx] coefficients p a F m) :
    Γ ⊢[PRAAx] coefficients p a (normalized F m) m := by
  unfold coefficients
  ipra_enter [hi] with [src] using [subst_coefficients,subst_normalized]
  refine congr _ (.eqRefl _) (normalized_at _ _ _ hi) ?_
  exact RationalIntegralBuffers.transfer _ (multiply_recode_right _ _) (get _ _ _ _ _ src hi)

theorem left_pad (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (len : Γ ⊢[PRAAx] length F ≐ m) (src : Γ ⊢[PRAAx] coefficients p a F m) :
    Γ ⊢[PRAAx] coefficients p a (leftPad F t) (t+m) := by
  unfold coefficients
  ipra_enter [hi] with [hp,len,src] using [subst_prime,subst_length,subst_coefficients,subst_leftPad]
  ipra_scope i sh Δ shifting [F,t]
  have room := lt_congr (.eqRefl i) (congrAdd (.eqRefl t') len.eqSymm) hi
  have e := pad_lookup F' t' i room
  ipra_cases (lt_or_le i t') as [early,late] with [hp,len,src,room,e]
  · exact congr _ (.eqRefl _) (e.eqTrans (pad_coefficient_before _ _ _ early)) (empty _ _ hp)
  · have hj := lt_congr (.eqRefl _) len (pad_tail_range _ _ _ late room)
    exact congr _ (.eqRefl _) (e.eqTrans (pad_coefficient_after _ _ _ late)) (get _ _ _ _ _ src hj)

theorem padded_normalized (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] coefficients p a F m) :
    Γ ⊢[PRAAx] coefficients p a (leftPad (normalized F m) t) (t+m) :=
  left_pad t hp (sequence_length _ _ _) (normalized_coefficients src)

#print axioms normalized_coefficients
#print axioms padded_normalized

end RationalWeightedLocal

end LeanProofs.IPRA.Analysis
