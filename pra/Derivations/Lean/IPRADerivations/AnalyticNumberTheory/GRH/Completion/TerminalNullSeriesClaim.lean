import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesWeights

/-! Discharge the local factorization for unit coordinates. Canonical
form follows from the original rational sum defining gamma. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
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

theorem gamma_item_well_formed (p N X Q c E A F m b z : PTm n)
    (hb : Γ ⊢[PRAAx] lt b m) (hz : Γ ⊢[PRAAx] lt z (succ N)) :
    Γ ⊢[PRAAx] wellFormed (tableItem (chosenGamma p N X Q c E A F m) b z) := by
  unfold tableItem
  ipra_rw [chosen_gamma_at p N X Q c E A F m b hb] using [RationalNormalForm.subst_wellFormed,subst_entry]
  unfold routedGamma
  ipra_rw [gamma_at p (entry E (entry F b)) N X (routedSeries X Q c (entry A (entry F b))) (Q*c) z hz] using [RationalNormalForm.subst_wellFormed]
  exact RationalFiniteSum.sum_well_formed _ _ _

theorem unit_input_claim (p V D I N A B m G Z b z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hb : Γ ⊢[PRAAx] lt b m) (hz : Γ ⊢[PRAAx] lt z (succ N))
    (form : Γ ⊢[PRAAx] wellFormed (tableItem A b z))
    (pos : Γ ⊢[PRAAx] le one (tableItem Z b z)) (hu : Γ ⊢[PRAAx] neg (dvd p (tableItem Z b z)))
    (hg : Γ ⊢[PRAAx] le (tableItem G b z) (V*I)) :
    Γ ⊢[PRAAx] inputClaim p V D I A G Z (zeroCharges N m) (unitTable A Z N m) b z := by
  unfold inputClaim
  ipra_rw [zero_charges_at N m b z hb hz,unit_table_at A Z N m b z hb hz] using [subst_seriesFactor]
  have h := (xi_integral_at p N A B m b ha hb).andE₁
  exact unit_series_factor p V D I (tableItem G b z) (tableItem Z b z) (tableItem A b z) hp pos hu hg (TerminalJetExponential.read p (entry A b) (succ N) z h hz) form

#print axioms gamma_item_well_formed
#print axioms unit_input_claim

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
