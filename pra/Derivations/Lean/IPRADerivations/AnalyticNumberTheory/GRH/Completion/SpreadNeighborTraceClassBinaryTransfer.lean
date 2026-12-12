import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryEstimate

/-! Replace the three-row exact frame of the binary factor by
the two actual conjugate observations. The new matrix is square,
with the cyclotomic exponent changing fastest in each block. -/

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

def fieldFrame (p q t : PTm n) :=
  kron (quadraticFrame (binaryClock q t)) (embeddings p q) two (phi q) two (phi q)

ipra_subst fieldFrame [subst_kron,subst_quadraticFrame,subst_binaryClock,subst_embeddings,phi]

theorem replace_entry (p t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q*two)) (hj : Γ ⊢[PRAAx] lt j (phi q*two)) :
    Γ ⊢[PRAAx] distanceBounded
      (cell (gram (fieldFrame p q t) (phi q*two) (phi q*two)) i j)
      (cell (gram (tensorFrame p q) (phi q*succ two) (phi q*two)) i j) one (unit t) := by
  have h := totient_positive q hq
  have u := outer h hi
  have v := outer h hj
  have left := gram_at (quadraticFrame (binaryClock q t)) (embeddings p q) two (phi q) h hi hj
  have right := (gram_at primal (embeddings p q) (succ two) (phi q) h hi hj).eqTrans
    (qmul_congr (SpreadMatrixTrace.read block_gram u v).eqSymm (.eqRefl _))
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (binary_scale t hq (inner i h) (inner j h) u v p)

theorem replace_binary (p t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] metricClose (gram (fieldFrame p q t) (phi q*two) (phi q*two))
      (gram (tensorFrame p q) (phi q*succ two) (phi q*two)) (phi q*two) (unit t) := by
  ipra_enter [hi,hj] with [hq] using [subst_gram,subst_fieldFrame,subst_tensorFrame,subst_unit,
    subst_distanceBounded,subst_cell,phi,one,two]
  exact replace_entry _ _ hq hi hj

theorem metric_read {A B d U : PTm n} (h : Γ ⊢[PRAAx] metricClose A B d U)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] distanceBounded (cell A i j) (cell B i j) one U := by
  have r : Γ ⊢[PRAAx] metricRow A B d U i := by
    ipra_elim h at i with [hi] using [metricClose,subst_metricRow]
  ipra_elim r at j with [hj] using [metricRow,subst_distanceBounded,subst_cell,one]

private theorem join_cell {x y z t : PTm n}
    (left : Γ ⊢[PRAAx] distanceBounded x y one (unit (succ t)))
    (right : Γ ⊢[PRAAx] distanceBounded y z one (unit (succ t))) :
    Γ ⊢[PRAAx] distanceBounded x z one (unit t) := by
  have u := unit_positive (Γ := Γ) (succ t)
  have dist := distance_triangle_same _ _ _ _ _ _ u left right
  exact distance_radius_mono _ _ _ _ _ _ u (unit_positive t)
    (le_congr (by ipra_ring) ((pw_succ two t).eqSymm.eqTrans (one_mul _).eqSymm)
      (le_refl (unit t*two))) dist

theorem metric_triangle {A B C d : PTm n} (t : PTm n)
    (left : Γ ⊢[PRAAx] metricClose A B d (unit (succ t)))
    (right : Γ ⊢[PRAAx] metricClose B C d (unit (succ t))) :
    Γ ⊢[PRAAx] metricClose A C d (unit t) := by
  ipra_enter [hi,hj] with [left,right] using [subst_metricClose,subst_unit,subst_distanceBounded,
    subst_cell,one]
  exact join_cell (metric_read left hi hj) (metric_read right hi hj)

#print axioms replace_binary
#print axioms metric_triangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
