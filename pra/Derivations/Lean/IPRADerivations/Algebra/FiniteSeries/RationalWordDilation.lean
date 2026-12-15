import IPRADerivations.Algebra.FiniteSeries.RationalWordTable
import IPRADerivations.Algebra.FiniteSeries.RationalRootWords
import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! # Realizing a packed rational series by dilation of a word table -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word_bound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients subst_coefficients read)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_one select_zero)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_word_dilation_at (p k F R S X d U A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d U))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    let q := pw p k
    let W := integralWordTable p k F R S X d U A
    let B := wordDilation q F d U p (wordTable d U q F W)
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d U i (entry (rationalWordTable d U A) i) (entry B i) := by
  intro q W B
  let e := rem i (wordBlock d U)
  let t := quo i (wordBlock d U)
  refine scaled_slot_congr (rational_word_at _ _ _ _ hi) (word_dilation_at _ _ _ _ _ _ _ hi) ?_
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d U)) zero) as [ok,miss] with [hp,ha,hi]
  · have w := word_of_mask d U i ok
    have he := word_bound _ _ _ _ w (word_degree_le d U i hi)
    have deg : _ ⊢[PRAAx] wordDegree d U e ≐ t := w.andE₂
    have eq := (word_table_hit d U q F W i hi ok).eqTrans (integral_word_at p k F R S X d U A e he)
    refine scaled_slot_congr (select_one _ _ _ (eqb_of_eq ok)) (scalar_right_congr _ _ _ eq) ?_
    refine .andI ?_ (.impI (.botE _ (Prf.hyp0.impE ok.wk)))
    ipra_rw [deg] using [subst_scaledEntry,subst_coeffScale,subst_integralRootAt]
    exact scaled_entry_integral _ _ _ _ _ _ _ _ hp (read _ _ _ _ ha he)
  · refine scaled_slot_zero hp (select_zero _ _ _ (eqb_of_ne miss)) ?_
    have nil := jet_support_at _ _ _ _ _ _ _ (word_table_support d U q F W) hi miss
    exact (scalar_right_congr _ _ _ nil).eqTrans (scalar_zero_vec _ _ _)

theorem integral_word_dilation (p k F R S X d U A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d U)) :
    let q := pw p k
    let W := integralWordTable p k F R S X d U A
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (rationalWordTable d U A)
      (wordDilation q F d U p (wordTable d U q F W)) := by
  dsimp only [scaledWords]
  ipra_enter [hi] with [hp,ha] using [subst_prime,subst_coefficients,subst_wordBlock,
    subst_scaledWordAt,subst_entry,subst_rationalWordTable,subst_wordDilation,subst_wordTable,
    subst_integralWordTable,pw]
  exact integral_word_dilation_at _ _ _ _ _ _ _ _ _ _ hp ha hi

#print axioms integral_word_dilation_at
#print axioms integral_word_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
