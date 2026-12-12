import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitTensor

/-! The leading reference of the ordinary conductor lattice
has a simultaneous entrywise approximation by actual primitive
column samples, with the binary factor evaluated exactly. -/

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

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborKronecker (tensor_width leading)

theorem tensor_close (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (tensorClock q t) p) :
    Γ ⊢[PRAAx] metricClose (gram (tensorFrame p q) (phi q*succ two) (phi q*two))
      (kron block (form (powerBasis q)) two (phi q) two (phi q)) (phi q*two) (unit t) := by
  ipra_enter [hi,hj] with [hq,late] using [subst_gram,subst_tensorFrame,subst_powerBasis,subst_form,
    subst_kron,subst_block,subst_tensorClock,subst_unit,subst_distanceBounded,subst_cell,phi,one,two]
  exact tensor_sample_entry _ hq late hi hj

theorem lattice_samples (Y : Family) (Q : PTm 1) (x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (late : Γ ⊢[PRAAx] le (tensorClock (inst1 Q x) t) p) :
    let Z := conductorLattice Y Q
    let d := Z.width x
    let f := inst1 Y.places x
    Γ ⊢[PRAAx] metricClose (gram (tensorFrame p (inst1 Q x)) (f*succ two) d)
      (inst2 Z.reference zero x) d (unit t) := by
  dsimp only [conductorLattice]
  ipra_rw [leading,tensor_width,width] using [subst_metricClose,subst_gram,subst_kron]
  simp only [inst1,subst_form,subst_powerBasis]
  exact tensor_close t hq late

#print axioms tensor_close
#print axioms lattice_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
