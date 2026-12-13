import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMoments

/-! Translate the solver residual by multiplying each sample by a
power and summing. This controls the missing last column of every
window, with a uniform error at a prescribed finite horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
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

open GaussianInverseBinomialRows (negative_congr)
open GaussianNamedDifference (negative_distance)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalMatrixFiniteSums (sum_negative)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalRoundedPower (multiplication_difference)
open TerminalGeneratorSide (generator)
open TerminalGeneratorRelation (negatives matched height at_negative)
open TerminalGeneratorCoefficients (cap coefficients)

def growth (m H Q N : PTm n) := m*(TerminalGeneratorRelation.cost m H Q * pw H N)
def drift (m H Q N : PTm n) := m*cap m H Q (pw H m) + (growth m H Q N + one)
def predicted (A P m E D : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  distanceBounded (cell (prediction (Syn.shift A) (Syn.shift P) (Syn.shift m)) (var 0) zero)
    (qnegative (power (entry (Syn.shift A) (var 0)) (Syn.shift m))) (Syn.shift E) (Syn.shift D))

ipra_subst growth
ipra_subst drift
ipra_subst predicted [Syn.subst_shift,Syn.shift_subst]

private theorem delayed_term (a x y B E D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (b : Γ ⊢[PRAAx] bounded a B one) (h : Γ ⊢[PRAAx] distanceBounded x y E D) :
    Γ ⊢[PRAAx] distanceBounded (qmul a x) (qmul a y) (E*B) D :=
  bound_congr ((multiplication_difference a x y).eqTrans (qmul_commutative _ _)).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_product_one_right hD h b)

theorem forecast_near (A P m t i H N E D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hiN : Γ ⊢[PRAAx] le (i+(t+m)) N)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (b : Γ ⊢[PRAAx] images A m H) (e : Γ ⊢[PRAAx] predicted A P m E D) :
    Γ ⊢[PRAAx] distanceBounded (cell (forecast A P m t) i zero)
      (qnegative (total (pure A m) m (i+(t+m)))) (m*(E*pw H N)) D := by
  have hm := le_trans (Common.one_le_succ _) hi
  have l := right_map_cell (delay A m t) (prediction A P m) m m m i zero hi hm
  have r := sum_negative (Γ := Γ) TerminalTraceSamples.body m (pairT (pure A m) (i+(t+m)))
  have p := GaussianFactorBudget.power_monotone_length H (i+t) N hH (by ipra_le sl hiN + sl (zero_le m))
  refine distance_congr l.eqSymm r (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_dist (E*pw H N) D [hj] with [hi,b,e,hD,p]
  ipra_scope j sh Δ shifting [A,P,m,t,i,H,N,E,D]
  ipra_specialize b at j as a with [hj] using [images]
  ipra_specialize e at j as d with [hj] using [predicted]
  have y := power_at A' m' (i'+(t'+m')) j hj
  have z : Δ ⊢[PRAAx] power (entry A' j) (i'+(t'+m')) ≐
      qmul (power (entry A' j) (i'+t')) (power (entry A' j) m') := by
    ipra_rw [← add_assoc i' t' m']
    exact power_add _ _ _
  have u := GaussianCoefficientNameBounds.bounded_radius_mono_one p
    (bounded_power_integer _ _ _ a)
  have v := delayed_term _ _ _ _ _ _ hD u d
  exact distance_congr ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (delay_at A' m' t' i' j hi hj) (.eqRefl _))).eqSymm
    ((multiply_negative_right _ _).eqTrans (negative_congr (y.eqTrans z).eqSymm))
    (.eqRefl _) (.eqRefl _) v

theorem fitted (A m H Q D R : PTm n) (g : Γ ⊢[PRAAx] generator A m H Q D R) :
    Γ ⊢[PRAAx] small (TerminalTraceGenerator.relation A m) m (cap m H Q (pw H m)) ⋏
      predicted A (TerminalTraceGenerator.relation A m) m (TerminalGeneratorRelation.cost m H Q) D := by
  unfold generator at g
  ipra_rcases g as ⟨ha,hH,hQ,b,sep,pay,ok,_⟩
  have rank := TerminalGeneratorRank.certified _ _ _ _ _ ha hH hQ b sep pay ok
  have f := matched _ _ _ ha (le_trans (Common.one_le_succ _) pay) rank ok
  have v := height _ _ _ b
  refine .andI (coefficients _ _ _ _ _ _ _ _ ha hH hQ b sep pay ok v f) ?_
  unfold predicted
  ipra_enter [hi] with [ha,hH,hQ,b,sep,pay,ok,v,f]
  exact distance_congr (.eqRefl _) (at_negative _ _ _ hi) (.eqRefl _) (.eqRefl _)
    (TerminalGeneratorResidual.at_image _ _ _ _ _ _ _ _ _ ha hH hQ b sep pay ok v f hi)

theorem row_error (A T P m t i H Q N D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hiN : Γ ⊢[PRAAx] le (i+(t+m)) N)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (b : Γ ⊢[PRAAx] images A m H) (e : Γ ⊢[PRAAx] tracks A T m N D)
    (h : Γ ⊢[PRAAx] small P m (cap m H Q (pw H m)))
    (p : Γ ⊢[PRAAx] predicted A P m (TerminalGeneratorRelation.cost m H Q) D) :
    Γ ⊢[PRAAx] distanceBounded (cell (observed T P m t) i zero)
      (qnegative (embed (trace T (i+(t+m))))) (drift m H Q N) D := by
  have x := delayed_perturb _ _ _ _ _ _ _ _ _ ha hi hiN hD h e
  have y := forecast_near _ _ _ _ _ _ _ _ _ hi hiN hH hD b p
  ipra_specialize e at (i+(t+m)) as z with [hiN] using [tracks]
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD x)
    (distance_triangle_same _ _ _ _ _ _ hD y (negative_distance _ _ _ _ hD z))

#print axioms forecast_near
#print axioms fitted
#print axioms row_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
