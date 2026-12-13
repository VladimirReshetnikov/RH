import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedStep

/-! The initial response is exactly one. A single finite sum of the
column heights bounds every step through a prescribed horizon. -/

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

open TerminalIndexedCompanion (unit unit_column)
open TerminalIndexedColumn (compose_at)
open TerminalIndexedLattice (start)

def weightBody : PTm 2 :=
  let X := fstT (var 1)
  let m := sndT (var 1)
  m * height (orbit X m (var 0)) m

def weightSum (X m L : PTm n) := ap2 (sumF weightBody) L (pairT X m)
ipra_subst weightSum

theorem paid_step (X m L j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (m * height (orbit X m j) m) (weightSum X m L) := by
  have e : Γ ⊢[PRAAx] inst2 weightBody j (pairT X m) ≐ m * height (orbit X m j) m := by
    ipra_eval [weightBody]
  exact le_congr e (.eqRefl _) (term_le_sum weightBody hj)

theorem initial (B X m i : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] response B X m i zero ≐ qone := by
  have hm := le_trans (Common.one_le_succ _) hi
  have v := (W_lookup B m i zero hi hm).eqTrans
    ((weight_upper _ _ _ (lt_congr (.eqRefl _) hb.eqSymm hi)).eqTrans (power_zero _))
  have u : Γ ⊢[PRAAx] orbit X m zero ≐ unit m := start _ _ _
  refine (first_read B (orbit X m zero) m i hb hi).eqSymm.eqTrans ?_
  ipra_rw [u] using [subst_lift,subst_mul]
  exact (compose_at (W B m) (unit_column m zero hm) hi hm hm).eqTrans
    ((TerminalIndexedScale.right (W B m) qone m i zero hi hm).eqTrans
      ((qmul_congr (.eqRefl _) v).eqTrans
        (qmul_one_right _ GaussianRationalSyntheticDivision.qone_canonical)))

#print axioms initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
