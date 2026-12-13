import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumStep

/-! The diagonal sum represents an actual rational with denominator one.
This follows by testing at a putative least prime of that denominator.
Cyclicity removes both Vandermonde factors without a norm loss. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric
  distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedMatrixAlgebra (matId matId_at rightMap_id_right rightMap_canonical)
open SpreadMatrixTrace (same read chain flip pre post assoc trace_eq cyclic tr diagonal diagonal_at)
open TerminalLatticePolynomial (inversePair subst_inversePair)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexedCompanion (unit)
open RationalGaussianEmbedding (embed)

open FactorVector (lpf_dvd' lpf_prime')
open RationalDeterminantPrimeIntegral
  (integerMatrix subst_integerMatrix integral_sum integralTerms subst_integralMatrix subst_integral)
open private integral_of_integer_matrix from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open RationalGaussianRealPart (embed_sum embedBody)
open RationalRowSpanGaussianEmbedding (matrix_lookup)

def whole (X m j : PTm n) := RationalFiniteSum.sum diagonal m (orbit X m j)
ipra_subst whole [RationalFiniteSum.subst_sum]

theorem whole_at (p X m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integerMatrix X m) : Γ ⊢[PRAAx] integral p (whole X m j) := by
  have a := TerminalIndexedLattice.integral_walk p X (unit m) m j hp
    (integral_of_integer_matrix _ _ _ hp h) (TerminalIndexedCompanion.integral_unit p m hp)
  refine integral_sum diagonal _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hi] with [a] using [subst_integral,subst_integralMatrix,TerminalIndexedLattice.subst_walk,
    TerminalIndexedCompanion.subst_unit]
  rw [diagonal_at]
  exact TerminalIndexedLattice.at_cell _ _ _ _ _ a hi hi

theorem whole_integer (X m j : PTm n) (h : Γ ⊢[PRAAx] integerMatrix X m) :
    Γ ⊢[PRAAx] denominatorOf (whole X m j) ≐ one := by
  refine .orE (lt_or_le one (denominatorOf (whole X m j))) ?_
    (le_antisymm Prf.hyp0 (denominator_positive _))
  ipra_branch large with [h]
  exact .botE _ (.impE (whole_at _ _ _ _ (lpf_prime' large) h) (lpf_dvd' large))

theorem lifted_trace (A m : PTm n) :
    Γ ⊢[PRAAx] tr (lift A m) m ≐ embed (RationalFiniteSum.sum diagonal m A) := by
  refine Prf.eqTrans ?_ (embed_sum _ _ _).eqSymm
  unfold tr
  ipra_qsum_congr [hi] using [subst_lift]
  simp only [embedBody,inst2,RationalGaussianEmbedding.subst_embed,diagonal,
    GaussianPolynomialDeterminantTerms.subst_cell,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact matrix_lookup _ _ _ _ _ hi hi

theorem spectral_trace (B X R m j : PTm n) (e : Γ ⊢[PRAAx] inversePair R (W B m) m m) :
    Γ ⊢[PRAAx] tr (spectral B X R m j) m ≐ embed (whole X m j) := by
  refine (cyclic _ _ _ _).eqTrans (Prf.eqTrans ?_ (lifted_trace _ _))
  exact trace_eq (chain (assoc _ _ _ _ _ _ _)
    (chain (pre _ _ e.andE₁) (rightMap_id_right _ _ _ (TerminalLatticeApprox.lift_canonical _ _))))

#print axioms whole_integer
#print axioms spectral_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
