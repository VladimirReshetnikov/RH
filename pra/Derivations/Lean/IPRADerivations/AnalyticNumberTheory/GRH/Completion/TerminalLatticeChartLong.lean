import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartTracking
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartForecast

/-! Derive all exact recurrence equations from a single finer generator
sample. The required accuracy uses the recovered polynomial, height,
separation and horizon. There is no singularity test on a bordered
matrix and no separate evidence about any recurrence row. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup W W_lookup weight_upper)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qadd qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerAlgebra (power_add qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_right)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalGeneratorCoefficients (column small coefficient_at)
open TerminalGeneratorHankel (images close power_at)
open TerminalGeneratorResidual (prediction)
open TerminalIndexedMatrix (mul)
open TerminalTraceGenerator (pure powers)
open TerminalTraceRecovery (trace subst_trace modulus subst_modulus)
open TerminalTraceSamples (total)

open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorCoefficients (cap)
open TerminalGeneratorRank (denominator)

def tracePrecision (P m H Q N : PTm n) :=
  num 4 + denominator m H Q + succ (drift m H Q N * spacing P m)

def survey (A T m N H Q D : PTm n) :=
  length A ≐ m ⋏ le one H ⋏ le one Q ⋏ images A m H ⋏ separation A Q ⋏
    le (tracePrecision (modulus T m) m H Q N) D ⋏ tracks A T m N D

ipra_subst tracePrecision
ipra_subst survey

private theorem range (m d N t i : PTm n) (hN : Γ ⊢[PRAAx] le (spanLength m d + m) N)
    (ht : Γ ⊢[PRAAx] le (t+m) (spanLength m d)) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (i+(t+m)) N := by
  ipra_le sl hN + sl ht + sl (le_of_lt hi)

theorem recurs_of_fit (A T m d N H Q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (spanLength m d + m) N)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hH : Γ ⊢[PRAAx] le one H)
    (b : Γ ⊢[PRAAx] images A m H) (e : Γ ⊢[PRAAx] tracks A T m N D)
    (h : Γ ⊢[PRAAx] small (modulus T m) m (cap m H Q (pw H m)))
    (p : Γ ⊢[PRAAx] predicted A (modulus T m) m (TerminalGeneratorRelation.cost m H Q) D)
    (pay : Γ ⊢[PRAAx] lt (drift m H Q N * spacing (modulus T m) m) D) :
    Γ ⊢[PRAAx] recurs T m d := by
  have hD := le_trans (Common.one_le_succ _) pay
  unfold recurs nullColumn
  ipra_enter [ht,hi] with [hN,ha,hH,b,e,h,p,pay,hD]
  ipra_scope [t,i] sh Δ shifting [A,T,m,d,N,H,Q,D]
  have a := range m' d' N' t i hN ht hi
  have z := row_error A' T' (modulus T' m') m' t i H' Q' N' D' hi a ha hH hD b e h p
  have c := discrepancy_denominator T' m' t i hi
  exact exact_row _ _ _ _ _ _ hi z (lt_of_le_of_lt (mul_le_mul_left _ c) pay)

private theorem funded (P m H Q N D : PTm n) (pay : Γ ⊢[PRAAx] le (tracePrecision P m H Q N) D) :
    Γ ⊢[PRAAx] le (num 4) D ⋏ le (denominator m H Q) D ⋏
      lt (drift m H Q N * spacing P m) D :=
  .andI (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) pay)
    (.andI (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) pay)
      (le_trans (le_add_left _ _) pay))

theorem recurs_of_survey (A T m d N H Q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (spanLength m d + m) N)
    (s : Γ ⊢[PRAAx] survey A T m N H Q D) :
    Γ ⊢[PRAAx] recurs T m d := by
  unfold survey at s
  ipra_rcases s as ⟨ha,hH,hQ,b,sep,pay,e⟩
  have a : Γ ⊢[PRAAx] le (m+m) N := by
    unfold spanLength at hN
    ipra_le sl hN + sl (zero_le (succ m*d + m))
  have c := funded _ _ _ _ _ _ pay
  have g := fine_generator _ _ _ _ _ _ _ ha hH hQ b sep c.andE₂.andE₁ c.andE₁ a e
  have r := fitted _ _ _ _ _ _ g.andE₁
  ipra_rw [g.andE₂] at r
  exact recurs_of_fit _ _ _ _ _ _ _ _ hN ha hH b e r.andE₁ r.andE₂ c.andE₂.andE₂

#print axioms recurs_of_fit
#print axioms recurs_of_survey

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
