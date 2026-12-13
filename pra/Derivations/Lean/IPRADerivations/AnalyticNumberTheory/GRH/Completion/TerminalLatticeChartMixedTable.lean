import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedRational

/-! Separate numerical measurements of a single table T of rational
joint traces from the exact reduction of their denominators after
applying the prime-dependent weights. -/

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

open RationalArithmetic (multiply subst_multiply)
open TerminalLatticeChart (nearInteger)

def numerical (G m B T j S : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ distanceBounded
    (shared (Syn.shift G) (Syn.shift m) (Syn.shift B) (var 0) (Syn.shift j))
    (embed (cell (Syn.shift T) (var 0) (Syn.shift j))) one (Syn.shift S))

def arithmeticRow (m T j w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    denominatorOf (multiply (Syn.shift w) (cell (Syn.shift T) (var 0) (Syn.shift j))) ≐ one)

def factorAt (p c F G m j : PTm n) :=
  weightAt (multiplier p (action c F G m) m j) c j

def requestAt (p c F G m H D j : PTm n) :=
  enough (factorAt p c F G m j) (price p (action c F G m) m j H D)

def testedAt (p c F G B T m H D j : PTm n) :=
  numerical G m B T j (requestAt p c F G m H D j) ⋏ arithmeticRow m T j (factorAt p c F G m j)

def testedTable (p c F G B T m L H D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ testedAt (Syn.shift p) (Syn.shift c) (Syn.shift F)
    (Syn.shift G) (Syn.shift B) (Syn.shift T) (Syn.shift m) (Syn.shift H) (Syn.shift D) (var 0))

ipra_subst numerical [Syn.subst_shift,Syn.shift_subst]
ipra_subst arithmeticRow [Syn.subst_shift,Syn.shift_subst,subst_multiply]
ipra_subst factorAt
ipra_subst requestAt
ipra_subst testedAt
ipra_subst testedTable [Syn.subst_shift,Syn.shift_subst]

theorem sample_of_table (p c F G B T m H D j : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] testedAt p c F G B T m H D j) :
    Γ ⊢[PRAAx] sampleAt p c F G B m H D j := by
  have r : Γ ⊢[PRAAx] le one (price p (action c F G m) m j H D) := positive _ _ _ _ hd
  unfold testedAt at h
  ipra_rcases h as ⟨num,den⟩
  unfold sampleAt observed
  ipra_enter [hi] with [r,num,den]
  ipra_scope i sh Δ shifting [G,m,B,T,j]
  ipra_specialize num at i as e with [hi] using [numerical]
  ipra_specialize den at i as d with [hi] using [arithmeticRow,subst_multiply]
  exact shared_integer _ _ _ _ _ _ _ (cell T' i j') _ r d e

theorem samples_of_table (p c F G B T m L H D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] testedTable p c F G B T m L H D) :
    Γ ⊢[PRAAx] samples p c F G B m L H D := by
  unfold samples
  ipra_enter [hj] with [hd,h]
  ipra_scope j sh Δ
  ipra_specialize h at j as b with [hj] using [testedTable]
  exact sample_of_table _ _ _ _ _ _ _ _ _ _ hd b

#print axioms samples_of_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
