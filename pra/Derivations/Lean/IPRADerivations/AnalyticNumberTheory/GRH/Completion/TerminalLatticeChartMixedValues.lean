import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedIterate

/-! Compute the charged observations on the given grid by evaluating
the actual coefficient rows. Their uniform cap is independent of
the grid, as are the costs charged to the monic residual. -/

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

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open GaussianRationalVariableHornerBudget (size_prefix)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianRationalReciprocal (bounded_product_one)

def polynomial (G m : PTm n) := values (coefficientRows G m) m (embed scalarZero)
def cap (c G m H : PTm n) := scalar c * size (polynomial G m) H (length (polynomial G m))

def valueBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  conjugateValue (fstT a) (sndT a) (fstT b) (entry (sndT b) (var 0))

def coordinates (c G m B : PTm n) :=
  sequence valueBody m (pairT (pairT c G) (pairT m B))

ipra_subst polynomial
ipra_subst cap
ipra_subst coordinates

theorem coordinate_at (c G m B i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coordinates c G m B) i ≐ conjugateValue c G m (entry B i) := by
  refine (sequence_decode valueBody (x := pairT (pairT c G) (pairT m B)) hi).eqTrans ?_
  ipra_eval [valueBody]

theorem value_bound (c G m z H : PTm n) (hz : Γ ⊢[PRAAx] bounded z H one) :
    Γ ⊢[PRAAx] bounded (conjugateValue c G m z) (cap c G m H) one :=
  bounded_product_one (bound c) (bounded_radius_mono_den (le_refl one)
    (denominator_positive _) (size_prefix (polynomial G m) H z _ hz (le_refl _)))

def demandAt (c F G m L H j R : PTm n) :=
  let X := action c F G m
  rootCost c F G m H * (succ (growth X m L (cap c G m H) j) * R)
ipra_subst demandAt

theorem response_bound (c F G m L H B i j R : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j L)
    (hy : Γ ⊢[PRAAx] bounded (entry B i) H one) (hr : Γ ⊢[PRAAx] le one R)
    (e : Γ ⊢[PRAAx] bounded (monic F m (entry B i)) one (demandAt c F G m L H j R)) :
    Γ ⊢[PRAAx] distanceBounded (response B (action c F G m) m i j)
      (power (entry (coordinates c G m B) i) j) one R := by
  let d := growth (action c F G m) m L (cap c G m H) j
  have hd := Common.one_le_mul _ _ (Common.one_le_succ d) hr
  have a := charged_defect c F G m B i H _ h hb hi hy hd e
  have u := iterate _ _ _ _ _ _ _ _ _ hb hi hd a (value_bound _ _ _ _ _ hy) hj
  ipra_rw [coordinate_at c G m B i hi]
  exact distance_radius_mono _ _ _ _ _ _ hd hr (by ipra_le sl (zero_le R)) u

#print axioms response_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
