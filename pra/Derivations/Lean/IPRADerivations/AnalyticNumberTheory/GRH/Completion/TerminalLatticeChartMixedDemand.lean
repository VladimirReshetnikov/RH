import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedLabels

/-! Sum the individual root demands over the finite orbit.
The demand uses the charged matrix, not the finer samples.
At a prime the same pure moment accuracy suffices for every
label and every exponent. -/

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

def multiplier (p X m j : PTm n) := cofactor p (spacing (orbit X m j) m)
def price (p X m j H D : PTm n) := precision (multiplier p X m j) m H D

def scheduleBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  succ (growth (sndT a) (fstT b) (sndT b) (fstT c) (var 0)) *
    price (fstT a) (sndT a) (fstT b) (var 0) (sndT c) d

def schedule (p X m L V H D : PTm n) :=
  ap2 (sumF scheduleBody) L (pairT (pairT (pairT p X) (pairT m L)) (pairT (pairT V H) D))

def demandFor (p c F G m L H D : PTm n) :=
  rootCost c F G m H * schedule p (action c F G m) m L (cap c G m H) H D

ipra_subst multiplier
ipra_subst price
ipra_subst schedule
ipra_subst demandFor

theorem schedule_paid (p X m L V H D j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (succ (growth X m L V j) * price p X m j H D) (schedule p X m L V H D) := by
  have e : Γ ⊢[PRAAx] inst2 scheduleBody j
      (pairT (pairT (pairT p X) (pairT m L)) (pairT (pairT V H) D)) ≐
      succ (growth X m L V j) * price p X m j H D := by
    ipra_eval [scheduleBody]
  exact le_congr e (.eqRefl _) (term_le_sum scheduleBody hj)

theorem demand_paid (p c F G m L H D j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (demandAt c F G m L H j (price p (action c F G m) m j H D))
      (demandFor p c F G m L H D) :=
  mul_le_mul_left _ (schedule_paid _ _ _ _ _ _ _ _ hj)

theorem demand_positive (c F G m L H j R : PTm n) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (demandAt c F G m L H j R) :=
  Common.one_le_mul _ _ (le_add_right _ _) (Common.one_le_mul _ _ (Common.one_le_succ _) hr)

#print axioms demand_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
