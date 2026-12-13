import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedShared

/-! An uncharged rational target may be reused at all primes.
Its numerical error is enlarged only by the absolute numerator
of the rational weight. The remaining arithmetic test is that
the reduced denominator of the weighted target is one. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorReadback (value)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalGeneratorHankel (images)

open RationalGaussianEmbedding (embed_multiply embed_recode)
open RationalArithmetic (multiply recode)
open RationalIntegerNormalization (normalize)
open TerminalLatticeChart (nearInteger)

def enough (w R : PTm n) := succ (scalar w) * R
ipra_subst enough

theorem to_integer (z x R : PTm n) (d : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (e : Γ ⊢[PRAAx] distanceBounded z (embed x) one R) : Γ ⊢[PRAAx] nearInteger z R := by
  have q := distance_congr (.eqRefl _) (embed_recode x).eqSymm (.eqRefl _) (.eqRefl _) e
  unfold recode at q
  ipra_rw [d] at q
  refine .exI (fstT x) ?_
  simpa [one,ZT.subst,numeratorOf] using q

theorem scaled_integer (z x w R : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (d : Γ ⊢[PRAAx] denominatorOf (multiply w x) ≐ one)
    (e : Γ ⊢[PRAAx] distanceBounded z (embed x) one (enough w R)) :
    Γ ⊢[PRAAx] nearInteger (qmul (embed w) z) R := by
  have h := Common.one_le_mul _ _ (Common.one_le_succ (scalar w)) hr
  have a := multiply_error _ _ _ _ _ _ h (bound w) e
  apply to_integer _ _ _ d
  exact distance_congr (.eqRefl _) (embed_multiply w x).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ h hr (by ipra_le sl (zero_le R)) a)

theorem shared_integer (J c G m B i j x R : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (d : Γ ⊢[PRAAx] denominatorOf (multiply (weightAt J c j) x) ≐ one)
    (e : Γ ⊢[PRAAx] distanceBounded (shared G m B i j) (embed x) one (enough (weightAt J c j) R)) :
    Γ ⊢[PRAAx] nearInteger (scaled J (joint B (coordinates c G m B) m i j)) R := by
  ipra_rw [factored J c G m B i j]
  exact scaled_integer _ _ _ _ hr d e

#print axioms shared_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
