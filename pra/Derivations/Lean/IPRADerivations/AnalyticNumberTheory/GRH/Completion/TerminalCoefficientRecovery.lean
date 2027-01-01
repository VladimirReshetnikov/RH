import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConstantRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTracePacket

/-! # Exact recovery of the marked group weights

The projector bounds the numerator of every scaled coefficient by
the group size. The precision for the pure traces therefore suffices
to recover the padded coefficient table computed from the companion. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total total_pos subst_args subst_total)
open LeanProofs.IPRA.Foundations.Table (cell table)
open IntegerHankelRecovery (constantCode subst_constantCode)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalPolynomialBuffersGaussianEmbedding (leftPad)
open RationalProjectedEnergy.Regular (central centralKernel subst_central subst_centralKernel
  symmetric_of_central scaledCoefficient subst_scaledCoefficient scaled_coefficient_height)
open TerminalGeneratorHankel (close subst_close)
open TerminalGeneratorProjection (observed_constant)
open TerminalLatticeCyclic (moments subst_moments)
open TerminalLatticeSource (integers subst_integers observed subst_observed)
open TerminalTracePacket (weights subst_weights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {q p d f m t w E D : PTm n}

def fixedBody (c : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let m := sndT a
  leftPad (constantCode (moments (fstT a) m) m
    (scaledCoefficient c (fstT b) (var 0) (sndT b))) (pred m)

def fixedWeights (c : PTm 2) (F m N w : PTm n) :=
  table (fixedBody c) N one (pairT (pairT F m) (pairT N w))

ipra_subst fixedWeights

theorem weights_cell (A m U N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (weights A m U N) i j ≐ TerminalTraceEvaluation.padded A m (cell U i zero) := by
  ipra_table hi hj [TerminalTracePacket.weightBody]

theorem fixed_at (c : PTm 2) (F m N w i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (fixedWeights c F m N w) i j ≐
      leftPad (constantCode (moments F m) m (scaledCoefficient c N i w)) (pred m) := by
  ipra_table hi hj [fixedBody,subst_constantCode,subst_moments,subst_scaledCoefficient]

theorem kernel_recovery (F u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (pr : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (hd : Γ ⊢[PRAAx] lt two D) (cost : Γ ⊢[PRAAx] le (total q p d f*D) E)
    (h : Γ ⊢[PRAAx] close (observed F m u) m E) :
    let N := total q p d f
    Γ ⊢[PRAAx] weights (observed F m u) m (column c m N w) N ≐ fixedWeights c F m N w := by
  intro N
  have he := le_trans (Common.one_le_mul _ _ (total_pos d f hq hp)
    (le_trans Common.one_le_two (le_of_lt hd))) cost
  unfold N
  ipra_table_ext [hi,hj] with [hm,int,rank,hq,hp,hc,pr,hd,cost,h,he] using
    [subst_total,subst_args,subst_column,subst_central,subst_centralKernel,subst_idempotent,
     subst_close,subst_integers,TerminalEulerRank.subst_test,subst_observed]
  ipra_scope [i,j] _ _ shifting [F,m,w,u]
  have z := scaled_coefficient_height hq hp hc pr (symmetric_of_central hq hp hc pr) hi
  have value := observed_constant F' u' hm int rank he hd (le_trans (mul_le_mul_right _ z) cost) h
  refine (weights_cell _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (fixed_at c F' m' _ w' i j hi hj).eqSymm)
  unfold TerminalTraceEvaluation.padded
  ipra_rw [column_at c m' w' hi,value] using [TerminalTraceGenerator.subst_element]

#print axioms subst_fixedWeights
#print axioms weights_cell
#print axioms fixed_at
#print axioms kernel_recovery

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
