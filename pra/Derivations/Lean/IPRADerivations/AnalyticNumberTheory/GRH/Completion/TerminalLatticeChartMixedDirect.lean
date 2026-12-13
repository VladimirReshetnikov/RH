import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedFit

/-! Compute the conjugate observations, instead of asking for a
list and a proof that every power column agrees with it. Only
integer proximity of the cofactor-scaled joint sums is used. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorReadback (value)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalGeneratorHankel (images)

open GaussianCoefficientNameBounds (bounded_radius_mono)
open TerminalGeneratorSide (generator subst_generator)
open TerminalGeneratorMonic (residual)
open TerminalTraceGenerator (relation)
open TerminalCrossScalar (rows subst_rows)

def sampleAt (p c F G B m H D j : PTm n) :=
  let X := action c F G m
  observed (multiplier p X m j) B (coordinates c G m B) m j (price p X m j H D)

def samples (p c F G B m L H D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ sampleAt (Syn.shift p) (Syn.shift c) (Syn.shift F)
    (Syn.shift G) (Syn.shift B) (Syn.shift m) (Syn.shift H) (Syn.shift D) (var 0))

ipra_subst sampleAt
ipra_subst samples [Syn.subst_shift,Syn.shift_subst]

theorem trial_at (p c F G B m L H Q D K j : PTm n)
    (h : Γ ⊢[PRAAx] fit p c F G B m L H Q D K) (hj : Γ ⊢[PRAAx] lt j L)
    (s : Γ ⊢[PRAAx] sampleAt p c F G B m H D j) :
    Γ ⊢[PRAAx] trial p B (coordinates c G m B) (action c F G m) m j H D :=
  .andI (matched_of_fit _ _ _ _ _ _ _ _ _ _ _ _ h hj) s

theorem concrete_trials (p c F G B m L H Q D K : PTm n)
    (h : Γ ⊢[PRAAx] fit p c F G B m L H Q D K)
    (s : Γ ⊢[PRAAx] samples p c F G B m L H D) :
    Γ ⊢[PRAAx] trials p B (coordinates c G m B) (action c F G m) m L H D := by
  unfold trials
  ipra_enter [hj] with [h,s]
  ipra_scope j sh Δ
  ipra_specialize s at j as b with [hj] using [samples]
  exact trial_at _ _ _ _ _ _ _ _ _ _ _ _ h hj b

theorem direct (p c F G B m L H Q D K : PTm n)
    (h : Γ ⊢[PRAAx] fit p c F G B m L H Q D K)
    (s : Γ ⊢[PRAAx] samples p c F G B m L H D) :
    Γ ⊢[PRAAx] conjugates p B (action c F G m) m L H D := by
  refine .exI (coordinates c G m B) ?_
  simpa only [subst_trials,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using
    concrete_trials _ _ _ _ _ _ _ _ _ _ _ h s

#print axioms direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
