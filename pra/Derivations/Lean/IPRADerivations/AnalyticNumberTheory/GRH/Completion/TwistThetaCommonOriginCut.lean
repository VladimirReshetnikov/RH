import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMollifierCut
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Pay the right mollifier origin cut at any shorter address prefix,
including the prefix ending just before the detector's first sample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonOriginCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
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
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (cell gridBody gridData subst_gridData originGrid cell_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The usual origin cell bound is uniform on the smaller index prefix.
Only the mesh denominator uses the full enclosing count. -/
theorem origin_prefix_bound (f phase : PTm 2) (S H N d T j p x z y C : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) (short : Γ ⊢[PRAAx] le S H)
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y)
    (values : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift N) (Syn.shift d) (succ (var 0)) (Syn.shift (T*H))
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z))
        (Syn.shift (C*(T*H))) (succ (var 0)))) :
    Γ ⊢[PRAAx] bounded (originGrid f phase S N d (T*H) j p x z y) C T := by
  let V := T*H
  have hV := positive_product T H hT hH
  have sumBound : Γ ⊢[PRAAx] bounded (originGrid f phase S N d V j p x z y) (S*C) V := by
    unfold originGrid
    apply qsum_bounded _ _ _ C V hV
    ipra_enter [hi] with [short, hV, phases, values] using [V, subst_gridData, subst_unitAmplitudes, subst_thetaSum]
    ipra_scope i sh Δ
    let b := sh T*sh H
    have before := lt_of_lt_of_le hi short
    ipra_specialize values at i as value with [before] using [subst_thetaSum, Syn.subst_subst, Syn.up_succ]
    have phaseUnit := amplitude_at phase (sh H) (sh y) i phases before
    have weighted := right_weight_bound _ _ (succ i) b (sh C) (Common.one_le_succ i) hV value phaseUnit
    have sampled := bounded_product _ _ one b (sh C) one hV (le_refl one) (radius_bounded one b hV) weighted
    exact bound_congr (cell_at f phase i (sh N) (sh d) b (sh j) (sh p) (sh x) (sh z) (sh y)).eqSymm
      (one_mul _) (Common.mul_one_right _) sampled
  have pay : Γ ⊢[PRAAx] le ((S*C)*T) (C*V) :=
    le_congr (by ipra_ring) (by dsimp only [V]; ipra_ring) (mul_le_mul_right (C*T) short)
  exact bounded_radius_mono _ _ _ _ _ hV hT pay sumBound

/-- The cut can keep the exact sample at 1/T and still pay the original
4/T error, by taking S to be one less than the enclosing origin count. -/
theorem native_mobius_short_cut_error (phase : PTm 2) (Q o c s S H L N d T p z y : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) (short : Γ ⊢[PRAAx] le S H)
    (clock : Γ ⊢[PRAAx] le (two*(T*H)*rowError) (unit s))
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase H y) :
    let f := rawMobiusCharacterBody
    let j := thetaParity Q o
    let x := nativeData Q o c s
    Γ ⊢[PRAAx] distanceBounded (originGrid f phase (S+L) N d (T*H) j p x z y)
      (mollifierGrid f phase S L N d (T*H) j p x z y) (num 4) T := by
  intro f j x
  let V := T*H
  let rows := gridBody f phase
  let args := gridData N d V j p x z y
  let tail := sum (offB rows) L (pairT S args)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hT hH
  have headBound : Γ ⊢[PRAAx] bounded (originGrid f phase S N d V j p x z y) (num 4) T := by
    apply origin_prefix_bound f phase S H N d T j p x z y (num 4) hT hH short phases
    ipra_enter [_hi] with [hQ, ho, late, hN, hV, clock] using [x, j, f, V, subst_count, subst_unit,
      subst_nativeData, subst_thetaParity]
    ipra_scope i sh _
    exact (selected_native_origin_bound (sh Q) (sh o) (sh c) (sh s) (sh N) (sh d) (succ i)
      (sh T*sh H) (sh p) (sh z) hQ ho late hN (Common.one_le_succ i) hV clock).andE₂
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) rows S L args
  have ordered := split.eqTrans (qadd_commutative (sum rows S args) tail)
  have cancel := (qsub_congr ordered (.eqRefl tail)).eqTrans
    (qadd_sub_cancel tail (sum rows S args) (sum_canonical rows S args))
  exact bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) headBound

#print axioms origin_prefix_bound
#print axioms native_mobius_short_cut_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonOriginCut
