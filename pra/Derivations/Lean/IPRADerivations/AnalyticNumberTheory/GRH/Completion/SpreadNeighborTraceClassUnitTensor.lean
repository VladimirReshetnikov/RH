import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductorLattice

/-! Extend the embedding realization to the ordinary two-block
metric. Only the cyclotomic component is sampled. The binary
component uses its exact three-row Gaussian frame. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open CharacterRootObservation (rootSample subst_rootSample rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalConjugation (point subst_point point_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul subst_qmul)
open TerminalVacuumCyclotomicCompactTrace (compactTerm compact_at subst_compactTerm powerTrace)
open TerminalVacuumCyclotomicPrimitiveLabels (label)
open CharacterCyclicRootMultiplication (cyclic_root_product cyclicProductBudget)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumRamanujanSchedule (phase)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open GaussianRationalRightMapRank (right_map_cell)
open TerminalVacuumRamanujanMobius (data subst_data)
open TerminalVacuumCyclotomicCompactTrace (compactBody)
variable {i j r : PTm n}

open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalDistanceOrder (distance_radius_mono)
open SpreadNeighborOrdinaryBlock (block blockValue block_at primal block_gram subst_block subst_primal)
open SpreadNeighborKronecker (outer inner gram_at kron subst_kron)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianCoefficientNameBounds (subst_unit)
open CenteredGeometricPrimeModelGuard (totient_positive)

def binaryCap : PTm n := one + one*one + num 4619*(two*two)
def tensorClock (q t : PTm n) := metricClock q (t+binaryLength binaryCap)

ipra_subst tensorClock [subst_metricClock,GaussianRootSchedule.subst_binaryLength,binaryCap]

theorem value_cap (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] le (blockValue i j) binaryCap := by
  unfold blockValue binaryCap
  exact Common.add_le_add (add_le_add_left _ (Common.mul_le_mul
    (GaussianMonicResidualRadius.monus_le_left _ _) (GaussianMonicResidualRadius.monus_le_left _ _)))
    (mul_le_mul_left _ (Common.mul_le_mul (le_of_lt hi) (le_of_lt hj)))

theorem tensor_scale {X Y t : PTm n} (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (close : Γ ⊢[PRAAx] distanceBounded X Y one (unit (t+binaryLength binaryCap))) :
    Γ ⊢[PRAAx] distanceBounded (qmul (cell block i j) X) (qmul (cell block i j) Y) one (unit t) := by
  let V := blockValue i j
  let s := t+binaryLength binaryCap
  have b : Γ ⊢[PRAAx] bounded (cell block i j) V one :=
    GaussianRationalReciprocal.bound_congr (block_at _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianNamedNaturalScale.natural_point_bound _)
  have pay : Γ ⊢[PRAAx] le (V*one*unit t) (one*unit s) := by
    have h := le_trans (value_cap hi hj) (binary_length_correct binaryCap).andE₁
    exact le_congr (congrMul (Common.mul_one_right _).eqSymm (.eqRefl _))
      ((mul_comm _ _).eqTrans ((pw_add two t _).eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right _ h)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) pay
    (distance_mul_left_one (unit_positive s) b close)

def tensorFrame (p q : PTm n) := kron primal (embeddings p q) (succ two) (phi q) two (phi q)
ipra_subst tensorFrame [subst_kron,subst_embeddings,subst_primal,phi]

theorem tensor_sample_entry (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (tensorClock q t) p)
    (hi : Γ ⊢[PRAAx] lt i (phi q*two)) (hj : Γ ⊢[PRAAx] lt j (phi q*two)) :
    Γ ⊢[PRAAx] distanceBounded
      (cell (gram (tensorFrame p q) (phi q*succ two) (phi q*two)) i j)
      (cell (kron block (form (powerBasis q)) two (phi q) two (phi q)) i j) one (unit t) := by
  have h := totient_positive q hq
  have u := outer h hi
  have v := outer h hj
  have e := (gram_at primal (embeddings p q) (succ two) (phi q) h hi hj).eqTrans
    (qmul_congr (SpreadMatrixTrace.read block_gram u v).eqSymm (.eqRefl _))
  exact distance_congr e.eqSymm (SpreadNeighborKronecker.read block (form (powerBasis q)) hi hj).eqSymm
    (.eqRefl _) (.eqRefl _) (tensor_scale u v (metric_at _ hq late (inner i h) (inner j h)))

#print axioms tensor_sample_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
