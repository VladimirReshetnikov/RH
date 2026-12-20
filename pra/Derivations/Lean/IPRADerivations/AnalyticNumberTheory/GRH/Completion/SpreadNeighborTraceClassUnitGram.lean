import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRamanujanCells

/-! The genuine matrix of primitive embeddings is evaluated at a
common phase clock. Its Hermitian Gram matrix converges entrywise to
the integral metric, including for the one-dimensional conductor. -/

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
open ReducedResidues (label)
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

def embeddingsBody : PTm 3 := compactTerm (fstT (var 2)) (sndT (var 2)) (var 1) (var 0)
def embeddings (p q : PTm n) := table embeddingsBody (phi q) (phi q) (pairT p q)

ipra_subst embeddings [subst_table,phi]
ipra_subst pairCost [pairBound,cyclicProductBudget,productBudget,CharacterRootWrappedProduct.wrapBudget]

theorem embedding_at (p : PTm n) (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] cell (embeddings p q) r i ≐ compactTerm p q i r := by
  refine (table_lookup embeddingsBody _ _ _ _ _ hr hi).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 embeddingsBody r i (pairT p q) ≐ _
  simp only [embeddingsBody,inst3,subst_compactTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (compactTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p q,snd_pair p q,.eqRefl i,.eqRefl r] using [subst_compactTerm]

theorem embedding_product (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q))
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (inst2 scalarBody r
      (scalarData (adjoint (embeddings p q) (phi q) (phi q)) (embeddings p q) i j))
      (inst2 compactBody r (data p q (offset q j i))) pairCost (unit t) := by
  have row := (SpreadNeighborKronecker.term (embeddings p q) hr hi j).eqTrans
    (qmul_congr (point_congr (embedding_at p hr hi)) (embedding_at p hr hj))
  exact distance_congr row.eqSymm (compact_at _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (sampled_pair j i r t hq late)

theorem embedding_trace (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q))
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (cell (gram (embeddings p q) (phi q) (phi q)) i j)
      (powerTrace p q (offset q j i)) (phi q*pairCost) (unit t) := by
  refine distance_congr (right_map_cell (adjoint (embeddings p q) (phi q) (phi q)) (embeddings p q)
    _ (phi q) _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  unfold powerTrace GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_dist pairCost (unit t) [hr] with [hq,hi,hj,late] using [subst_pairCost,subst_scalarData,
    subst_adjoint,subst_embeddings,subst_data,subst_offset,phi,one,GaussianCoefficientNameBounds.subst_unit,
    CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  exact embedding_product _ hq hr hi hj late

theorem embedding_metric (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q))
    (mul : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (late : Γ ⊢[PRAAx] le (phase q t) p) :
    Γ ⊢[PRAAx] distanceBounded (cell (gram (embeddings p q) (phi q) (phi q)) i j)
      (cell (form (powerBasis q)) i j) (phi q*pairCost+one) (unit t) := by
  have eq := (basis_entry hj hi).eqTrans ((exchanged_product q j i).eqTrans (basis_entry hi hj).eqSymm)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t) (embedding_trace t hq hi hj mul)
    (distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) (sampled_entry t hq hj hi late))

#print axioms embedding_trace
#print axioms embedding_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
