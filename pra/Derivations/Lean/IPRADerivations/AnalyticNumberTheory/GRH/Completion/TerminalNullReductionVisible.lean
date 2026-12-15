import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! Embed the natural and signed readings of a local matrix coefficient into the Gaussian congruence calculation. -/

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
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFubini (rowBody row_entry rowSumBody row_sum_at)
open GaussianRationalTupleExpansion (rowProduct subst_rowProduct)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIntegralCoefficientCertificate (integerScalar subst_integerScalar)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral qDivisible_congr)
open RationalGaussianRealPart (embedBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem visible_integral (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (visibleNat x) := by
  apply q_integral_embed hp
  refine .impI ?_
  exact .botE _ (.impE (ValuationMul.not_dvd_one hp.andE₁.wk)
    (dvd_congr (RationalIntegerNormalization.normalize_unit_denominator _) Prf.hyp0))

theorem visible_remainder (p k t z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] z ≐ rem t (pw p k)) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat z) (visibleNat t) :=
  q_agree_congr (visible_congr hz.eqSymm) (.eqRefl _) (q_agree_embed hp (agree_remainder p k t hp))

theorem visible_basis (p k Z i N j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (basisWeights (pw p k) Z i N) j))
      (integerScalar (cell Z i j)) :=
  q_agree_congr (visible_congr (basis_weight_at _ _ _ _ _ hj).eqSymm) (.eqRefl _)
    (q_agree_embed hp (basis_agreement _ _ _ hp))

#print axioms visible_integral
#print axioms visible_remainder
#print axioms visible_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
