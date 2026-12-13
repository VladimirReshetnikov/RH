import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorRelation

/-! A rectangular shift of the Hankel equations. The first m columns
of every integer window are approximated by a shifted transposed
Vandermonde times the original evaluation matrix. -/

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


def tracks (A T m N D : PTm n) := Fm.all (le (var 0) (Syn.shift N) ⟶
  distanceBounded (total (pure (Syn.shift A) (Syn.shift m)) (Syn.shift m) (var 0))
    (embed (trace (Syn.shift T) (var 0))) one (Syn.shift D))

def delayBody : PTm 3 :=
  power (entry (fstT (var 2)) (var 1)) (var 0 + sndT (var 2))
def delay (A m t : PTm n) := table delayBody m m (pairT A t)
def observed (T P m t : PTm n) := mul (matrix (window T m t) m m) (column P m) m
def forecast (A P m t : PTm n) := mul (delay A m t) (prediction A P m) m

ipra_subst tracks [Syn.subst_shift,Syn.shift_subst]
ipra_subst delay
ipra_subst observed
ipra_subst forecast

theorem delay_at (A m t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (delay A m t) i j ≐ power (entry A j) (i+t) := by
  refine (table_lookup delayBody m m (pairT A t) i j hi hj).eqTrans ?_
  ipra_eval [delayBody]

theorem window_at (T m t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] cell (window T m t) i j ≐ trace T (i+(t+j)) := by
  refine (table_lookup windowBody m (succ m) (pairT T t) i j hi (by ipra_le sl hj)).eqTrans ?_
  ipra_eval [windowBody]

theorem delayed_product (A m t i j : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (delay A m t) (W A m) m) i j ≐ total (pure A m) m (i+(t+j)) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  unfold scalarDot total
  ipra_qsum_congr [hk] with [ha,hi,hj]
  ipra_scope k sh Δ shifting [A,m,t,i,j]
  have h := lt_congr (.eqRefl _) ha.eqSymm hk
  have y := (W_lookup A' m' k j' hk hj).eqTrans (weight_upper _ _ _ h)
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (delay_at _ _ _ _ _ hi hk) y).eqTrans ?_)
  have r := power_at A' m' (i'+(t'+j')) k hk
  exact ((power_add _ _ _).eqSymm.eqTrans (by ipra_rw [add_assoc i' t' j']; exact r.eqSymm))

open private term from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorResidual

theorem delayed_perturb (A T P m N D C t i : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hi : Γ ⊢[PRAAx] lt i m)
    (hiN : Γ ⊢[PRAAx] le (i+(t+m)) N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] small P m C) (e : Γ ⊢[PRAAx] tracks A T m N D) :
    Γ ⊢[PRAAx] distanceBounded (cell (forecast A P m t) i zero)
      (cell (observed T P m t) i zero) (m*C) D := by
  have hm := le_trans (Common.one_le_succ _) hi
  have l := (TerminalIndexedMatrix.get (TerminalIndexedMatrix.assoc (delay A m t) (W A m)
    (column P m) m) hi hm).eqSymm.eqTrans (right_map_cell _ _ _ _ _ _ _ hi hm)
  have r := right_map_cell (matrix (window T m t) m m) (column P m) m m m i zero hi hm
  refine distance_congr l.eqSymm r.eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_dist C D [hj] with [ha,hi,hiN,hD,h,e]
  ipra_scope j sh Δ shifting [A,m,i,t,T,N]
  have p : Δ ⊢[PRAAx] le (i'+(t'+j)) N' := le_trans (add_le_add₂ (le_refl i') (add_le_add₂ (le_refl t') (le_of_lt hj))) hiN
  ipra_specialize e at (i'+(t'+j)) as d with [p] using [tracks]
  ipra_specialize h at j as b with [hj] using [small]
  have x := delayed_product A' m' t' i' j ha hi hj
  have y := (matrix_lookup (window T' m' t') m' m' i' j hi hj).eqTrans
    (embed_congr (window_at _ _ _ _ _ hi (le_of_lt hj)))
  exact distance_congr ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr x (.eqRefl _))).eqSymm
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr y (.eqRefl _))).eqSymm
    (.eqRefl _) (.eqRefl _) (term _ _ _ _ _ hD d b)

#print axioms delayed_product
#print axioms delayed_perturb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
