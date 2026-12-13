import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesRecord

/-! Evaluate the replay record, including the original exponential
scalar and every rational multiplier. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem series_scalar_reorder (b u q s : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply b u) (multiply q s) ≐ multiply s (multiply b (multiply u q)) :=
  (multiply_associative _ _ _).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_associative _ _ _)))

theorem series_pack_term (p W D I J G Z C U M u x i b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] integral p b)
    (hf : Γ ⊢[PRAAx] seriesFactors p W D I G Z C U M u x i) :
    let v := seriesPack p W D I J G Z C U i b
    Γ ⊢[PRAAx] integral p (powerScalar v) ⋏
      powerTerm p W D v ≐ multiply (TerminalJetExponential.scalar p D I i)
        (multiply b (pickProduct lastRows M i u x)) := by
  intro v
  have h := series_prefix _ _ _ _ _ _ _ _ _ _ _ _ hp hf
  refine .andI (integral_congr p (pack_scalar _ _ _ _ _ _)
    (integral_multiply _ _ _ hp hb h.andE₁)) ?_
  refine (pack_term _ _ _ _ _ _ _ _ _).eqTrans ((multiply_congr (.eqRefl _)
    (series_power_fraction _ _ _ _ _ _ _ _ _ hp hW hD h.andE₂.andE₁)).eqTrans ?_)
  exact (series_scalar_reorder _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_congr (.eqRefl _) h.andE₂.andE₂.eqSymm))

#print axioms series_scalar_reorder
#print axioms series_pack_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
