import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryTransfer

/-! The leading ordinary trace form is the limit of the square
embedding Grams. Each row corresponds to one of the two conjugate
quadratic samples paired with one primitive cyclotomic label.
This calculation does not assume a Galois enumeration for an
independently presented number field. -/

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

open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMatrixFiniteSums (scalarDot)
open CharacterRootWrappedProduct (root_sample_bounded)
open TerminalVacuumCyclotomicPrimitiveLabels (label)

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborKronecker (tensor_width)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)

theorem lattice_embeddings (Y : Family) (Q : PTm 1) (x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (late : Γ ⊢[PRAAx] le (tensorClock (inst1 Q x) (succ t)) p) :
    let Z := conductorLattice Y Q
    let d := Z.width x
    Γ ⊢[PRAAx] metricClose (gram (fieldFrame p (inst1 Q x) (succ t)) d d)
      (inst2 Z.reference zero x) d (unit t) := by
  intro Z d
  refine metric_triangle t ?_ (lattice_samples Y Q x (succ t) hq width late)
  dsimp only [d,Z,conductorLattice]
  ipra_rw [tensor_width,width] using [subst_metricClose,subst_gram]
  exact replace_binary p (succ t) hq

theorem field_metric (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (tensorClock q (succ t)) p) :
    let d := phi q*two
    Γ ⊢[PRAAx] metricClose (gram (fieldFrame p q (succ t)) d d)
      (kron block (form (powerBasis q)) two (phi q) two (phi q)) d (unit t) :=
  metric_triangle t (replace_binary p (succ t) hq) (tensor_close (succ t) hq late)

theorem cofinal_field (x t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let c := conductor q x
    let f := fullCount q x
    let A := fieldFrame (tensorClock c (succ t)) c (succ t)
    Γ ⊢[PRAAx] metricClose (gram A (f*two) (f*two))
      (kron block (form (powerBasis c)) two f two f) (f*two) (unit t) :=
  field_metric t (conductor_positive x hq) (le_refl _)

#print axioms lattice_embeddings
#print axioms cofinal_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
