import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedStart

/-! Iterate the charged recurrence at one fixed label by
quantifier-free induction. The cap is computed from the orbit
length, the first columns and the conjugate radius. -/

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

open GaussianRationalPowerDifference (distance_refl_zero)

def growth (X m L V j : PTm n) := pw (succ V) j * weightSum X m L
ipra_subst growth

theorem growth_step (X m L V j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (m * height (orbit X m j) m + V * growth X m L V j)
      (growth X m L V (succ j)) := by
  have t := paid_step X m L j hj
  have a := mul_le_mul_right (weightSum X m L)
    (pw_one_le (Common.one_le_succ (Γ := Γ) V) j)
  unfold growth
  ipra_rw [pw_succ (succ V) j]
  ipra_le sl t + sl a

theorem advance (B X m i y L V j D : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hi : Γ ⊢[PRAAx] lt i m)
    (hd : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] defect B X m i y D)
    (hy : Γ ⊢[PRAAx] bounded y V one) (hj : Γ ⊢[PRAAx] lt j L)
    (ih : Γ ⊢[PRAAx] distanceBounded (response B X m i j) (power y j) (growth X m L V j) D) :
    Γ ⊢[PRAAx] distanceBounded (response B X m i (succ j)) (power y (succ j))
      (growth X m L V (succ j)) D := by
  have a := step _ _ _ _ _ j _ hb hi hd e
  have b := multiply_error _ _ _ _ _ _ hd hy ih
  have c := (qmul_commutative (Γ := Γ) y (power y j)).eqTrans (power_succ y j).eqSymm
  exact distance_radius_mono_same hd (growth_step _ _ _ _ _ hj)
    (distance_congr (.eqRefl _) c (.eqRefl _) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hd a b))

theorem iterate (B X m i y L V j D : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hi : Γ ⊢[PRAAx] lt i m)
    (hd : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] defect B X m i y D)
    (hy : Γ ⊢[PRAAx] bounded y V one) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] distanceBounded (response B X m i j) (power y j) (growth X m L V j) D := by
  ipra_induct_upto j (by trivial) using [subst_response,subst_growth]
  · exact distance_radius_mono_same hd (zero_le _)
      (distance_congr (initial B X m i hb hi).eqSymm (power_zero y).eqSymm
        (.eqRefl _) (.eqRefl _) (distance_refl_zero _ _ hd))
  · ipra_step [ih,hk] with [hb,hi,hd,e,hy,hj] using [subst_response,subst_growth]
    exact advance _ _ _ _ _ _ _ _ _ hb hi hd e hy (le_trans hk hj) ih

#print axioms iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
