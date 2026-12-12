import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryOrder

/-! Read the four quadrants of the native square embedding
matrix. A unit residue supplies the cyclotomic phase and the
same label occurs once for each quadratic conjugate. -/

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

variable {t : PTm n}
open SpreadNeighborRepeatedColumns (offset_lt)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalVacuumCyclotomicPrimitiveLabels (below unit_label)

theorem field_cell {a b z : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q))
    (e : Γ ⊢[PRAAx] cell (quadraticFrame (binaryClock q t)) a b ≐ z) (p : PTm n) :
    Γ ⊢[PRAAx] cell (fieldFrame p q t) (phi q*a+r) (phi q*b+i) ≐ qmul z (compactTerm p q i r) := by
  have f := le_trans (Common.one_le_succ _) hi
  have v := div_mod_unique_at (q := b) (Common.pos_of_one_le f) (.eqRefl _) hi
  refine (SpreadNeighborKronecker.read_pair _ _ ha hr (offset_lt hi hb)).eqTrans ?_
  ipra_rw [v.andE₁,v.andE₂] using [subst_qmul,subst_cell]
  exact qmul_congr e (embedding_at p hr hi)

theorem field_first {a : PTm n} (p t : PTm n) (ha : Γ ⊢[PRAAx] lt a two)
    (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] cell (fieldFrame p q t) (phi q*a+r) (phi q*zero+i) ≐ compactTerm p q i r := by
  refine (field_cell (t := t) ha (b := zero) (by ipra_le!) hr hi (first_col _ ha) p).eqTrans ?_
  exact (qmul_congr natural_point_one (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (rootSample_canonical _ _ _)))

theorem field_quadrants (p t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    let A := fieldFrame p q t
    let u := upperRoot (binaryClock q t)
    let z := rootSample p q (rem (i*label q r) q)
    let d := phi q
    Γ ⊢[PRAAx] lt (label q r) q ⋏ (gcd q (label q r) ≐ one) ⋏
      (cell A r i ≐ z) ⋏ (cell A (d+r) i ≐ z) ⋏
      (cell A r (d+i) ≐ qmul u z) ⋏ (cell A (d+r) (d+i) ≐ qmul (point u) z) := by
  have h₀ : Γ ⊢[PRAAx] lt zero two := by ipra_le!
  have h₁ : Γ ⊢[PRAAx] lt one two := by ipra_le!
  have zz := field_first p t h₀ hr hi
  have oz := field_first p t h₁ hr hi
  have zo := field_cell (t := t) h₀ h₁ hr hi (second_upper _) p
  have oo := field_cell (t := t) h₁ h₁ hr hi (second_lower _) p
  have z (j : PTm n) : Γ ⊢[PRAAx] phi q*zero+j ≐ j := by ipra_ring
  have o (j : PTm n) : Γ ⊢[PRAAx] phi q*one+j ≐ phi q+j := by ipra_ring
  ipra_rw [z r,z i] at zz using [subst_cell]
  ipra_rw [o r,z i] at oz using [subst_cell]
  ipra_rw [z r,o i] at zo using [subst_cell]
  ipra_rw [o r,o i] at oo using [subst_cell]
  exact .andI (below q r hr) (.andI (unit_label q r hq hr) (.andI zz (.andI oz (.andI zo oo))))

#print axioms field_quadrants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
