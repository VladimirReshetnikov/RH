import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryMetric

/-! The sampled primitive Gram is bounded independently of its phase
clock. This pays for the separate observation of the quadratic basis. -/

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

def embeddingCap (q : PTm n) := phi q * (pairBound*pairBound)
def binaryClock (q t : PTm n) := t+binaryLength (embeddingCap q)

ipra_subst pairBound
ipra_subst embeddingCap [pairBound,phi]
ipra_subst binaryClock [subst_embeddingCap,GaussianRootSchedule.subst_binaryLength]

theorem unit_cell_bound (p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] bounded (cell (embeddings p q) r i) pairBound one :=
  bound_congr (embedding_at p hr hi).eqSymm (.eqRefl _) (.eqRefl _)
    (root_sample_bounded p q _ hq
      (le_of_lt (div_mod_at (x := i*label q r) (Common.pos_of_one_le hq)).andE₂))

theorem unit_gram_bound (p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] bounded (cell (gram (embeddings p q) (phi q) (phi q)) i j) (embeddingCap q) one := by
  refine bound_congr (right_map_cell (adjoint (embeddings p q) (phi q) (phi q)) (embeddings p q)
    _ (phi q) _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot embeddingCap
  ipra_qsum_bound (pairBound*pairBound) one [hr] with [hq,hi,hj] using [subst_scalarData,
    subst_adjoint,subst_embeddings,phi,one,subst_pairBound]
  exact bound_congr (SpreadNeighborKronecker.term _ hr hi _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (point_bound _ _ _ (le_refl one) (unit_cell_bound (Syn.shift p) hq hr hi))
      (unit_cell_bound (Syn.shift p) hq hr hj))

theorem binary_scale {u v : PTm n} (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q))
    (hu : Γ ⊢[PRAAx] lt u two) (hv : Γ ⊢[PRAAx] lt v two) (p : PTm n) :
    let M := cell (gram (embeddings p q) (phi q) (phi q)) i j
    Γ ⊢[PRAAx] distanceBounded (qmul (cell (gram (quadraticFrame (binaryClock q t)) two two) u v) M)
      (qmul (cell block u v) M) one (unit t) := by
  let s := binaryClock q t
  have h := distance_mul_left_one (unit_positive s) (unit_gram_bound p hq hi hj)
    (quadratic_metric s hu hv)
  have pay : Γ ⊢[PRAAx] le (embeddingCap q*one*unit t) (one*unit s) :=
    le_congr (congrMul (Common.mul_one_right _).eqSymm (.eqRefl _))
      ((mul_comm _ _).eqTrans ((pw_add two t _).eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right _ (binary_length_correct (embeddingCap q)).andE₁)
  exact distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) pay h)

#print axioms unit_gram_bound
#print axioms binary_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
