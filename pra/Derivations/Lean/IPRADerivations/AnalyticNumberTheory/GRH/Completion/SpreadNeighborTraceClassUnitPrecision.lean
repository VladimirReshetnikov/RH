import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitGram

/-! A single computable root precision works for all pairs of
columns of the primitive embedding matrix. Precision is expressed
in binary digits and is independent of the matrix indices. -/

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
open TerminalVacuumRamanujanSchedule (errorBits subst_phase)
open GaussianCoefficientNameBounds (subst_unit)
open GaussianRationalMetric (subst_distanceBounded)

def metricBits (q t : PTm n) := t+binaryLength (phi q*pairCost+one)
def metricClock (q t : PTm n) := phase q (metricBits q t)
ipra_subst metricBits [phi,subst_pairCost,GaussianRootSchedule.subst_binaryLength]
ipra_subst metricClock [subst_phase,subst_metricBits]

theorem metric_at (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (metricClock q t) p)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] distanceBounded (cell (gram (embeddings p q) (phi q) (phi q)) i j)
      (cell (form (powerBasis q)) i j) one (unit t) := by
  let E := phi q*pairCost+one
  let s := metricBits q t
  have floor : Γ ⊢[PRAAx] le (phasePrecisionFloor s) (metricClock q t) := by
    unfold metricClock phase phasePrecisionFloor errorBits
    exact add_le_add_right _ (le_trans (le_add_right _ _) (le_add_right _ _))
  have paid : Γ ⊢[PRAAx] le (E*unit t) (one*unit s) := by
    have eq : Γ ⊢[PRAAx] unit (binaryLength E)*unit t ≐ one*unit s :=
      (mul_comm _ _).eqTrans ((pw_add two t _).eqSymm.eqTrans (one_mul _).eqSymm)
    exact le_congr (.eqRefl _) eq (mul_le_mul_right (unit t) (binary_length_correct E).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) paid
    (embedding_metric s hq hi hj (le_trans floor late) late)

def metricRow (A B d U i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ distanceBounded
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)) one (Syn.shift U))

def metricClose (A B d U : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ metricRow (Syn.shift A) (Syn.shift B) (Syn.shift d) (Syn.shift U) (var 0))

ipra_subst metricRow [Syn.subst_shift,Syn.shift_subst,subst_distanceBounded,subst_cell]
ipra_subst metricClose [Syn.subst_shift,Syn.shift_subst,subst_metricRow]

theorem primitive_metric (t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (metricClock q t) p) :
    Γ ⊢[PRAAx] metricClose (gram (embeddings p q) (phi q) (phi q)) (form (powerBasis q)) (phi q) (unit t) := by
  ipra_enter [hi,hj] with [hq,late] using [subst_gram,subst_embeddings,subst_powerBasis,subst_form,
    subst_metricClock,subst_unit,subst_distanceBounded,subst_cell,phi,one]
  exact metric_at _ hq late hi hj

open PrimeRemainderAdmissibleConductor (conductor)
open FinalLevelPlaceCount (fullCount)
open SpreadNeighborIntegral (integral)
open SpreadMatrixTrace (same)

/-- At the count used by the arithmetic source, the integral form
is simultaneously an exact rational Gram matrix and the entrywise
limit of the genuine primitive embedding Grams. -/
theorem cofinal_metric (x t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (metricClock (conductor q x) t) p) :
    let c := conductor q x
    let z := powerBasis c
    let d := fullCount q x
    Γ ⊢[PRAAx] integral (form z) d ⋏
      same (form z) (gram (frame z) (height z) d) d d ⋏
      metricClose (gram (embeddings p c) d d) (form z) d (unit t) := by
  have h := conductor_positive x hq
  have exactForm := basis_metric h
  exact .andI exactForm.andE₁ (.andI exactForm.andE₂ (primitive_metric t h late))

#print axioms cofinal_metric
#print axioms metric_at
#print axioms primitive_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
