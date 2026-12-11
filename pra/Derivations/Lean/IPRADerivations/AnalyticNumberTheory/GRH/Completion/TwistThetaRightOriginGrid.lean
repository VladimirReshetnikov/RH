import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueEntries
import IPRADerivations.Core.EvalTactics

/-! The finite initial interval of the right-edge reciprocal Mellin sum.
With time denominator `T*H` its first `H` positive endpoints integrate a
unit-phase weighted native Möbius theta sum within the radius `4/T`. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightOriginGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCharacterAmplitudes (rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError subst_nativeData)
open TwistThetaOriginBound (right_weight_bound selected_native_origin_bound)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaRetainedPrimitiveData (thetaParity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cell (f phase : PTm 2) (i N d V j p x z y : PTm n) : PTm n :=
  let U := succ i
  let value := thetaSum f N d U V j p x z
  qmul (radiusPoint one V) (qmul (qmul value (radiusPoint U V)) (inst2 phase i y))

ipra_subst cell [subst_radiusPoint, subst_thetaSum, subst_inst2]

def gridData (N d V j p x z y : PTm n) : PTm n :=
  pairT (pairT N d) (pairT (pairT V j) (pairT (pairT p x) (pairT z y)))

ipra_subst gridData

def gridBody (f phase : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := fstT (sndT (sndT (var 1)))
  let e := sndT (sndT (sndT (var 1)))
  cell f phase (var 0) (fstT a) (sndT a) (fstT b) (sndT b)
    (fstT c) (sndT c) (fstT e) (sndT e)

def originGrid (f phase : PTm 2) (H N d V j p x z y : PTm n) : PTm n :=
  sum (gridBody f phase) H (gridData N d V j p x z y)

theorem cell_at (f phase : PTm 2) (i N d V j p x z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (gridBody f phase) i (gridData N d V j p x z y) ≐ cell f phase i N d V j p x z y := by
  simp only [gridBody, inst2, gridData, subst_cell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp

private theorem cell_bound (f phase : PTm 2) (i N d V j p x z y C : PTm n)
    (hV : Γ ⊢[PRAAx] le one V)
    (value : Γ ⊢[PRAAx] bounded (thetaSum f N d (succ i) V j p x z) (C*V) (succ i))
    (phaseUnit : Γ ⊢[PRAAx] bounded (inst2 phase i y) one one) :
    Γ ⊢[PRAAx] bounded (cell f phase i N d V j p x z y) C V := by
  have weighted := right_weight_bound _ _ (succ i) V C (Common.one_le_succ i) hV value phaseUnit
  exact bound_congr (.eqRefl _) (one_mul C) (Common.mul_one_right V)
    (bounded_product _ _ one V C one hV (le_refl one) (radius_bounded one V hV) weighted)

/-- The uniform right endpoint grid closes at exactly `1/T`.
The phase row carries the imaginary part of the Mellin power. -/
theorem origin_grid_bound (f phase : PTm 2) (H N d T j p x z y C : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y)
    (values : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (Syn.shift d) (succ (var 0)) (Syn.shift (T*H))
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z))
        (Syn.shift (C*(T*H))) (succ (var 0)))) :
    Γ ⊢[PRAAx] bounded (originGrid f phase H N d (T*H) j p x z y) C T := by
  let V := T*H
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT,hH] using [V]
  have summed : Γ ⊢[PRAAx] bounded (originGrid f phase H N d V j p x z y) (H*C) V := by
    unfold originGrid
    apply qsum_bounded _ _ _ C V hV
    ipra_enter [hi] with [hV, phases, values] using [V, subst_gridData, subst_unitAmplitudes, subst_thetaSum]
    ipra_scope i sh _
    let fineDen := sh T*sh H
    ipra_specialize values at i as value with [hi] using [subst_thetaSum, Syn.subst_subst, Syn.up_succ]
    have phaseUnit := amplitude_at phase (sh H) (sh y) i phases hi
    exact bound_congr (cell_at f phase i (sh N) (sh d) fineDen (sh j) (sh p) (sh x) (sh z) (sh y)).eqSymm
      (.eqRefl _) (.eqRefl _) (cell_bound f phase i (sh N) (sh d) fineDen (sh j) (sh p) (sh x) (sh z)
        (sh y) (sh C) hV value phaseUnit)
  have pay : Γ ⊢[PRAAx] le ((H*C)*T) (C*V) := by ipra_le! using [V]
  exact bounded_radius_mono _ _ _ _ _ hV hT pay summed

/-- At the native later primitive and Gaussian clocks, deleting the
first `1/T` of the right-edge Möbius grid costs at most `4/T`. -/
theorem native_mobius_origin_grid (phase : PTm 2) (Q o c s H N d T p z y : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (clock : Γ ⊢[PRAAx] le (two*(T*H)*rowError) (unit s))
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y) :
    Γ ⊢[PRAAx] bounded (originGrid rawMobiusCharacterBody phase H N d (T*H)
      (thetaParity Q o) p (nativeData Q o c s) z y) (num 4) T := by
  have hV : Γ ⊢[PRAAx] le one (T*H) := by ipra_pos with [hT,hH]
  apply origin_grid_bound rawMobiusCharacterBody phase H N d T (thetaParity Q o) p
    (nativeData Q o c s) z y (num 4) hT hH phases
  ipra_enter [_hi] with [hQ,ho,late,hN,hV,clock]
    using [subst_count, subst_unit, subst_nativeData, subst_thetaParity]
  ipra_scope i sh _
  exact (selected_native_origin_bound (sh Q) (sh o) (sh c) (sh s) (sh N) (sh d) (succ i)
    (sh T*sh H) (sh p) (sh z) hQ ho late hN (Common.one_le_succ i) hV clock).andE₂

#print axioms origin_grid_bound
#print axioms native_mobius_origin_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightOriginGrid
