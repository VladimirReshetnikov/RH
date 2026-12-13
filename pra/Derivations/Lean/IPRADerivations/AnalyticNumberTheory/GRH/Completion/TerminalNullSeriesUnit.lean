import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesNetwork

/-! Two local sources of a coefficient factorization. An integral
multiple can have any prime-to-p denominator and a signed numerator.
A unit coordinate of low enough grade can also be divided out exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalRepresentations (represents_multiply)
open RationalDeterminantPrimeIntegral (integral_normalize)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fraction_series_factor (p V D I g z c b : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b) (hu : Γ ⊢[PRAAx] neg (dvd p b))
    (hg : Γ ⊢[PRAAx] le g (V*I + V*D*c)) :
    Γ ⊢[PRAAx] seriesFactor p V D I g z c (normalize a b)
      (normalize (a * ZT.ofNat (pw p c * z)) b) := by
  refine .andI (integral_normalize _ _ _ hp hb hu) (.andI hg ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hb)
    (RationalArithmetic.multiply_guard _ _) (normalize_preserves_value _ _ hb)
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ hb)
      (normalize_preserves_value _ _ (le_refl one))) hb (Common.one_le_mul _ _ hb (le_refl one)) ?_
  ipra_lc

def unitWeight (y z : PTm n) := multiply y (normalize (ZT.ofNat one) z)
ipra_subst unitWeight [ZT.subst_ofNat]

theorem series_cancel_unit (p z : PTm n) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] multiply (normalize (ZT.ofNat one) z) (seriesNumber p zero z) ≐ scalarOne := by
  unfold seriesNumber
  ipra_rw [pw_zero,one_mul] using [subst_normalize,ZT.subst_ofNat,subst_multiply]
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one))
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ hz)
      (normalize_preserves_value _ _ (le_refl one))) (normalize_preserves_value _ _ (le_refl one))
    (Common.one_le_mul _ _ hz (le_refl one)) (le_refl one) ?_
  ipra_lc

theorem unit_series_factor (p V D I g z y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one z) (hu : Γ ⊢[PRAAx] neg (dvd p z))
    (hg : Γ ⊢[PRAAx] le g (V*I)) (hy : Γ ⊢[PRAAx] integral p y)
    (form : Γ ⊢[PRAAx] wellFormed y) :
    Γ ⊢[PRAAx] seriesFactor p V D I g z zero (unitWeight y z) y := by
  refine .andI (integral_multiply _ _ _ hp hy (integral_normalize _ _ _ hp hz hu))
    (.andI (le_trans hg (le_add_right _ _)) ?_)
  exact ((multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (series_cancel_unit p z hz)).eqTrans
      (RationalSumConstants.multiply_one_right _ form))).eqSymm

#print axioms fraction_series_factor
#print axioms series_cancel_unit
#print axioms unit_series_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
