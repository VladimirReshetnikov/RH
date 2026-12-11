import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierHigh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.BinderTactics

/-! The exact time-one row adjoins the compact detector prefix to the
high-time suffix on the positive-numerator grid. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierHighCut

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum sum_shift_first)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right bounded_sum)
open GaussianRationalSyntheticDivision (qadd_congr)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes amplitude_at)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (cell gridBody gridData subst_gridData cell_at)
open TwistThetaRightPhase (gridPhase grid_phase_at)
open TwistThetaOriginalTruncation (thetaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On the original finite suffix, separate the row at time one from every
subsequent row by its exact positive-numerator address. -/
theorem inclusive_suffix_split (f phase : PTm 2) (L N d V j p x z y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] mollifierGrid f phase (pred V) (succ L) N d V j p x z y ≐
      qadd (cell f phase (pred V) N d V j p x z y) (mollifierGrid f phase V L N d V j p x z y) := by
  let body := gridBody f phase
  let data := gridData N d V j p x z y
  have headIndex : Γ ⊢[PRAAx] inst2 body (pred V+zero) data ≐ inst2 body (pred V) data := by
    ipra_congr (inst2 body (var 0) (var 1) : PTm 2) with [add_zero (pred V), .eqRefl data]
  have first := (inst2_offB_pair (Γ := Γ) body zero (pred V) data).eqTrans
    (headIndex.eqTrans (cell_at f phase (pred V) N d V j p x z y))
  have start := Common.pos_of_one_le hV
  have rest : Γ ⊢[PRAAx] sum (shiftBody (offB body)) L (pairT (pred V) data) ≐ sum (offB body) L (pairT V data) := by
    ipra_qsum_congr [_hi] with [start] using [data, subst_gridData]
    let t := gridData (Syn.shift N) (Syn.shift d) (Syn.shift V) (Syn.shift j)
      (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift y)
    have index := ((add_succ (pred (Syn.shift V)) (var 0)).eqTrans
      (succ_add (pred (Syn.shift V)) (var 0)).eqSymm).eqTrans (congrAdd start.eqSymm (.eqRefl (var 0)))
    ipra_congr (inst2 body (var 0) (var 1) : PTm 2) with [index, .eqRefl t] using [t, Syn.shift]
  exact (sum_shift_first (offB body) L (pairT (pred V) data)).eqTrans (qadd_congr first rest)

private theorem boundary_cell_bound (f : PTm 2) (N d V j p x z q w R B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (cell f gridPhase (pred V) N d V j p x z (TwistThetaRightPhase.gridData q w B V)) two V := by
  let i := pred V
  let a := succ i
  let Θ := thetaSum f N d a V j p x z
  let t := radiusPoint a V
  let u := inst2 gridPhase i (TwistThetaRightPhase.gridData q w B V)
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have fixed := Common.pos_of_one_le hV
  have atOne : Γ ⊢[PRAAx] le V a := le_congr fixed.eqSymm (.eqRefl _) (le_refl a)
  have hS : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B a V := .andI hR.andE₁ (.andI ha hV)
  have h := (TwistThetaStripTimePhase.phase_bounds q w R B a V hR hS (.orI₁ (.andI right atOne))).andE₁
  have phase := bound_congr (grid_phase_at q w B V i).eqSymm (.eqRefl _) (.eqRefl _) h
  have theta := TwistThetaTailIntegrand.theta_bound f N d a V j p x z hN ha hV hj amp
  have sq := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono atOne atOne
  have cap : Γ ⊢[PRAAx] bounded Θ two one := by
    ipra_radius_mono theta with [ha,sq]
  have atMost : Γ ⊢[PRAAx] le a V := le_congr fixed (.eqRefl _) (le_refl V)
  have time : Γ ⊢[PRAAx] bounded t one one := by
    ipra_radius_mono (radius_bounded a V hV) with [atMost]
  have first := bound_congr (.eqRefl _) (Common.mul_one_right two) (.eqRefl _)
    (bounded_product_one_right (le_refl one) cap time)
  have second := bound_congr (.eqRefl _) (Common.mul_one_right two) (.eqRefl _)
    (bounded_product_one_right (le_refl one) first phase)
  exact bound_congr (.eqRefl _) (one_mul two) (Common.mul_one_right V)
    (bounded_product _ _ one V two one hV (le_refl one) (radius_bounded one V hV) second)

/-- Include the exact time-one row in the high tail. It costs at most one
extra unit on every mesh of denominator at least two. -/
theorem inclusive_high_bound (f : PTm 2) (L N d V j p x z q w R B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le two V) (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (mollifierGrid f gridPhase (pred V) (succ L) N d V j p x z
      (TwistThetaRightPhase.gridData q w B V)) (num 3) one := by
  let data := TwistThetaRightPhase.gridData q w B V
  have hp := le_trans Common.one_le_two hV
  have head := boundary_cell_bound f N d V j p x z q w R B hN hp hj amp hR right
  have cap : Γ ⊢[PRAAx] bounded (cell f gridPhase (pred V) N d V j p x z data) one one := by
    ipra_radius_mono head with [hV]
  have highAmp : Γ ⊢[PRAAx] TwistThetaRightDirichletPrefix.amplitudeCap f N x one := by
    unfold TwistThetaRightDirichletPrefix.amplitudeCap
    ipra_enter [hi] with [amp] using [subst_unitAmplitudes]
    simpa [Syn.shift, one] using amplitude_at f (Syn.shift N) (Syn.shift x) (var 0) amp hi
  have tail := TwistThetaStripMollifierHigh.high_mollifier_bound f L N d V j p x z one q w R B hN hp hj highAmp hR right
  have total := bounded_sum _ _ one one (one+one) one (le_refl one) (le_refl one) cap tail
  exact bound_congr (inclusive_suffix_split f gridPhase L N d V j p x z data hp).eqSymm
    (by ipra_ring) (by ipra_ring) total

#print axioms inclusive_high_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierHighCut
