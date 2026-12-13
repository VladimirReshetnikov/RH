import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumPowers

/-! Compute the inverse of the sampled Vandermonde matrix and its
entry bound from the separation already used for the Hankel solver. -/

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

open GaussianCharacteristicFactorBounds (entryBounds rowBounds entry_bound_at subst_entryBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianFactorBudget (power_monotone_length)
open TerminalGeneratorHankel (images power_at)

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalFiberVandermonde (W_shape)
open GaussianRationalSquareInverse (right_identity inverse_bound_at)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open GaussianRationalReciprocal (reciprocal_identity)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_zero_left)
open TerminalGeneratorRank (inverseBound)
open TerminalLatticeBlocks (dual)
open TerminalLatticeChart (integerMoments)
open RationalDeterminantPrimeIntegral (integerMatrix)

def inverseCap (m H Q : PTm n) := GaussianScalarCramerBound.cost m (pw H m) one (inverseBound m Q)
def spectralDemand (m C H Q N D : PTm n) := budget m (dualCap m C (inverseCap m H Q) N) H N D
ipra_subst inverseCap
ipra_subst spectralDemand

theorem vandermonde_entries (B m H : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (h : Γ ⊢[PRAAx] images B m H) :
    Γ ⊢[PRAAx] entryBounds (W B m) m (pw H m) := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hb,hh,h]
  ipra_scope [i,j] sh Δ shifting [B,m,H]
  ipra_specialize h at i as b with [hi] using [images]
  have e := (W_lookup B' m' i j hi hj).eqTrans (weight_upper _ _ _ (lt_congr (.eqRefl _) hb.eqSymm hi))
  exact bounded_radius_mono_one (power_monotone_length H' j m' hh (le_of_lt hj))
    (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (GaussianRationalPowerDifference.bounded_power_integer _ _ _ b))

theorem dual_data (B m H Q : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q) :
    Γ ⊢[PRAAx] inversePair (dual (W B m) m) (W B m) m m ⋏
      entryBounds (dual (W B m) m) m (inverseCap m H Q) := by
  have r : Γ ⊢[PRAAx] reciprocalBound (W B m) m (inverseBound m Q) :=
    reciprocal_of_separated_roots _ _ _ hb hq sep
  have nonzero : Γ ⊢[PRAAx] neg (scalarDet (W B m) m ≐ qzero) :=
    .impI (GaussianRationalCurveFibers.gaussian_one_nonzero.impE
      ((reciprocal_identity _ r.andE₁).eqSymm.wk.eqTrans
        ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))))
  refine .andI (TerminalLatticeBlocks.inverse _ _ (W_shape _ _) nonzero) ?_
  have rank := GaussianScalarDeterminantDeficiency.full_rank_of_nonzero _ _ (W_shape _ _) nonzero
  have id := right_identity _ _ (GaussianRationalTransposeRank.full _ _ (W_shape _ _) rank)
  have bound := vandermonde_entries B m H hb hh h
  have hp := pw_one_le hh m
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hp,bound,r,id] using [reciprocalBound,TerminalLatticeBlocks.subst_dual,
    GaussianScalarIdentityDeterminant.subst_identityEntries,GaussianRationalMatrixFiniteSums.subst_matrixProduct,
    GaussianRationalSquareInverse.subst_table]
  exact inverse_bound_at _ _ _ _ _ _ _ hp bound r id hi hj

theorem integer_of_separation (B X m C H Q N D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (wholeX : Γ ⊢[PRAAx] integerMatrix X m) (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C)
    (e : Γ ⊢[PRAAx] eigen B X m (spectralDemand m C H Q N D)) :
    Γ ⊢[PRAAx] integerMoments B m N D := by
  have t := dual_data B m H Q hb hh hq h sep
  exact integer_of_eigen _ _ _ _ _ _ _ _ _ hd wholeX a t.andE₂ t.andE₁ h e

#print axioms dual_data
#print axioms integer_of_separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
