import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedResidual

/-! A row defect of at most 1/D gives an approximate scalar
recurrence for the first-column evaluations of all powers.
The step cost is computed from the current first column alone. -/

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

open GaussianRationalFiniteSum (sum_multiply)
open private term from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorResidual

def response (B X m i j : PTm n) := value (read (orbit X m j) m) m (entry B i)
ipra_subst response

theorem column_small (Z m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (cell (lift Z m) j zero) (height Z m) one := by
  have h := height_bound (Γ := Γ) Z m
  ipra_specialize h at j as e with [hj] using [small]
  exact GaussianRationalReciprocal.bound_congr
    ((column_at Z m j hj).eqTrans (matrix_lookup _ _ _ _ _ hj
      (le_trans (Common.one_le_succ _) hj)).eqSymm) (.eqRefl _) (.eqRefl _) e

theorem applied (B X Z m i y D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] defect B X m i y D) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul y (scalarDot (W B m) (lift Z m) m i zero))
      (scalarDot (mul (W B m) (lift X m) m) (lift Z m) m i zero)
      (m * height Z m) D := by
  unfold scalarDot
  refine distance_congr (sum_multiply scalarBody _ _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist (height Z m) D [hj] with [hd,e] using [subst_lift,subst_mul]
  ipra_scope j sh Δ shifting [B,X,Z,m,i,y]
  ipra_specialize e at j as r with [hj] using [defect,subst_lift,subst_mul]
  have b := column_small Z' m' j hj
  have a := (qmul_congr (.eqRefl y') (scalar_body_at (Γ := Δ) (W B' m') (lift Z' m') i' zero j)).eqTrans
    (qmul_associative _ _ _).eqSymm
  exact distance_congr a.eqSymm (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (term _ _ _ _ _ hd r b)

theorem step (B X m i y j D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] defect B X m i y D) :
    Γ ⊢[PRAAx] distanceBounded (response B X m i (succ j))
      (qmul y (response B X m i j)) (m * height (orbit X m j) m) D := by
  have hm := le_trans (Common.one_le_succ _) hi
  have a := (right_map_cell (Γ := Γ) (W B m) (lift (orbit X m j) m) m m m i zero hi hm).eqSymm.eqTrans
    (first_read _ _ _ _ hb hi)
  have b := (successor_read B X m i j hb hi).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hm)
  exact distance_symmetric _ _ _ _ hd
    (distance_congr (qmul_congr (.eqRefl _) a) b.eqSymm (.eqRefl _) (.eqRefl _)
      (applied _ _ _ _ _ _ _ hd e))

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
