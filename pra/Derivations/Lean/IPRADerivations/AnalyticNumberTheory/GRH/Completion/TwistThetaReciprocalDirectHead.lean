import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNaturalRadiusFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSquareRootMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistCharacterPowerBound

/-! The ordinary positive right endpoints before the reciprocal seam
integrate the inverse-square-root Mellin weight without a Poisson
comparison. The theta norm radius may come from a finite Abel bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDirectHead

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded squaredTolerance qnormSq)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalConvexEndpointBudget (order_of_upper)
open RationalNonnegativePowers (fraction_congr)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaLeftMellinFineCells (powerPrecision)
open TwistThetaNaturalRadiusFold (radiusRows bounded_by_natural_fold)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaReciprocalOriginalRows (originalBody originalData original_at subst_originalData unitSample observation)
open TwistThetaSquareRootMesh (increment incrementBody scale increment_at increment_budget increment_square_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_radius (p w R B b V Q : PTm n)
    (source : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source w R B two b V)
    (pay : Γ ⊢[PRAAx] le (two*V) (Q*Q*b)) :
    let x := powerData w B b V
    Γ ⊢[PRAAx] bounded (ap2 powerF (squarePrecision powerF p x) x) Q one := by
  intro x
  let y := ap2 powerF (squarePrecision powerF p x) x
  have hb := source.andE₂.andE₁.andE₁
  have below := source.andE₂.andE₂
  have hU := unit_positive (Γ := Γ) p
  have oneUnit := fraction_order one (unit p) V b hU hb
    (le_congr (Common.mul_one_right b).eqSymm (.eqRefl _)
      (le_trans below (le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hU))))
  have named : Γ ⊢[PRAAx] rationalLE (qnormSq y) (add (fraction V b) (fraction one (unit p))) :=
    order_of_upper _ _ one (unit p) hU
      (TwistThetaStripMollifierLowPower.original_squared_upper p w R B b V source)
  have combined := transitive named
    (rationalLE_congr (.eqRefl _) (add_fraction_same V V b hb)
      (add_monotone _ _ _ _ (reflexive _) oneUnit))
  change Γ ⊢[PRAAx] rationalLE (qnormSq y) (fraction (Q*Q) (one*one))
  exact transitive combined (fraction_order (V+V) b (Q*Q) (one*one) hb (by ipra_pos)
    (le_congr (by ipra_ring) (.eqRefl _) pay))

/-- A row-wise theta cap proportional to the square root of the
conductor yields an integrated native head cap proportional only to C. -/
theorem direct_head_prefix_bound (f : PTm 2) (P A L V C N prime k p x z Hpow w R B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (short : Γ ⊢[PRAAx] le L A) (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (thetaCaps : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      bounded (thetaSum f (Syn.shift N) (succ (Syn.shift prime)) (succ (var 0)) (Syn.shift V)
        (Syn.shift k) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift (C*scale P)) one)) :
    Γ ⊢[PRAAx] bounded (sum (originalBody f) L (originalData N prime zero V k p x z Hpow V w B)) (num 40*C) one := by
  let d := originalData N prime zero V k p x z Hpow V w B
  let F := num 128*C*P
  have rows : Γ ⊢[PRAAx] radiusRows (originalBody f) incrementBody L d (scale A) F V := by
    unfold radiusRows
    ipra_enter [hi] with [hP, hA, hV, short, seam, phase, thetaCaps]
      using [d, F, subst_originalData, TwistThetaSquareRootMesh.subst_scale,
        GaussianEulerLowerPowerCoefficients.subst_source, subst_thetaSum]
    let sh (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let b := succ i
    let M := scale (sh P)
    let rootScale := scale (sh A)
    let inc := increment rootScale i
    let Q := num 32*M*inc
    let s := powerPrecision (sh V) (sh Hpow)
    let u := powerData (sh w) (sh B) b (sh V)
    let g := ap2 powerF (squarePrecision powerF s u) u
    let v := thetaSum f (sh N) (succ (sh prime)) b (sh V) (sh k) (sh p) (sh x) (sh z)
    have hb : Δ ⊢[PRAAx] le one b := Common.one_le_succ i
    have pos : Δ ⊢[PRAAx] le one (num 16*sh P) := GaussianRationalHorner.positive_product
      (num 16) (sh P) (by ipra_pos) hP
    have inside : Δ ⊢[PRAAx] le (sh A) (num 16*(sh P*sh A)) :=
      le_congr (one_mul (sh A)) (by ipra_ring) (mul_le_mul_right (sh A) pos)
    have bV : Δ ⊢[PRAAx] le b (sh V) := le_trans (le_trans hi short) (le_congr (.eqRefl _) seam inside)
    have hs : Δ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source (sh w) (sh R) (sh B) two b (sh V) :=
      .andI phase (.andI (.andI hb hV) bV)
    have hL : Δ ⊢[PRAAx] le one rootScale := by ipra_pos using [rootScale, scale]
    have MLower : Δ ⊢[PRAAx] le (sh P) (M*M) := le_of_lt (lt_isqrt_succ_sq (sh P))
    have edge : Δ ⊢[PRAAx] le (sh A) ((num 4*inc)*(num 4*inc)*b) :=
      le_trans (increment_budget (sh A) hA).andE₁ (increment_square_lower rootScale i hL)
    have coins : Δ ⊢[PRAAx] le (two*sh V) (Q*Q*b) := by
      have prod := Common.mul_le_mul MLower edge
      have factor : Δ ⊢[PRAAx] le (num 512) (num 1024) := by ipra_le!
      have ready : Δ ⊢[PRAAx] le (num 32*(sh P*sh A)) (Q*Q*b) :=
        le_trans (mul_le_mul_left (num 32) prod)
          (le_congr (by ipra_ring) (by unfold Q; ipra_ring)
            (mul_le_mul_right (M*M*inc*inc*b) factor))
      have mesh : Δ ⊢[PRAAx] num 16*(sh P*sh A) ≐ sh V := seam
      exact le_congr ((congrMul (.eqRefl two) mesh.eqSymm).eqTrans (by ipra_ring)).eqSymm (.eqRefl _) ready
    have amplitude : Δ ⊢[PRAAx] bounded v (sh C*M) one := by
      ipra_specialize thetaCaps at i as cap with [hi] using [subst_thetaSum, TwistThetaSquareRootMesh.subst_scale, Syn.subst_subst, Syn.up_succ]
      exact cap
    have power := power_radius s (sh w) (sh R) (sh B) b (sh V) Q hs coins
    have value := bounded_product_one_right (le_refl one) power amplitude
    have scaled := bounded_product_one_right hV (radius_bounded one (sh V) hV) value
    have bRead : Δ ⊢[PRAAx] succ zero+i ≐ b := (succ_add zero i).eqTrans (congrSucc (zero_add i))
    have term : Δ ⊢[PRAAx] unitSample f (sh N) (sh prime) (succ zero+i) (sh V) (sh k) (sh p)
          (sh x) (sh z) s (sh w) (sh B) ≐ qmul (radiusPoint one (sh V)) (qmul g v) := by
      change _ ⊢[PRAAx] unitSample f (sh N) (sh prime) (succ zero+i) (sh V) (sh k) (sh p)
        (sh x) (sh z) s (sh w) (sh B) ≐ unitSample f (sh N) (sh prime) b (sh V) (sh k) (sh p)
        (sh x) (sh z) s (sh w) (sh B)
      ipra_congr (unitSample f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
        with [.eqRefl _, .eqRefl _, bRead, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
          .eqRefl _, .eqRefl _, .eqRefl _] using [TwistThetaReciprocalOriginalRows.subst_unitSample]
    have read := (original_at f i (sh N) (sh prime) zero (sh V) (sh k) (sh p) (sh x) (sh z) (sh Hpow)
      (sh V) (sh w) (sh B)).eqTrans term
    rw [increment_at]
    have cap : Δ ⊢[PRAAx] le (M*M) ((two*two)*(sh P)) := TwistCharacterPowerBound.upper_root_square (sh P) hP
    have clear : Δ ⊢[PRAAx] le ((one*(Q*(sh C*M)))*(sh V)) ((num 128*sh C*sh P*inc)*(sh V)) :=
      mul_le_mul_right (sh V) (le_congr (by unfold Q; ipra_ring) (by ipra_ring)
        (mul_le_mul_left (num 32*sh C*inc) cap))
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ hV hV clear scaled)
  have result := bounded_by_natural_fold (originalBody f) incrementBody L d (scale A) F V hV rows
  let r := scale A
  have endpoint : Γ ⊢[PRAAx] le (TwistThetaSquareRootMesh.root r L) (TwistThetaSquareRootMesh.root r A) :=
    Isqrt.le_of_sq_le (le_trans (isqrt_le (r*r*L)) (mul_le_mul_left (r*r) short))
  have partialCount : Γ ⊢[PRAAx] le (ap2 (sumF incrementBody) L r) (ap2 (sumF incrementBody) A r) :=
    le_congr (TwistThetaSquareRootMesh.increment_sum L r).eqSymm
      (TwistThetaSquareRootMesh.increment_sum A r).eqSymm (add_le_add₂ endpoint short)
  have count := le_trans partialCount (increment_budget A hA).andE₂
  have total : Γ ⊢[PRAAx] le (F*ap2 (sumF incrementBody) L (scale A)) ((num 40*C)*V) :=
    le_trans (mul_le_mul_left F count)
      (le_congr (.eqRefl _) (congrMul (.eqRefl _) seam)
        (by unfold F; ipra_le!))
  refine bounded_radius_mono _ _ V (num 40*C) one hV (le_refl one) ?_ result
  exact le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) total

/-- Integrate the full prefix ending at the exact reciprocal seam. -/
theorem direct_head_bound (f : PTm 2) (P A V C N prime k p x z Hpow w R B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V)
    (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (thetaCaps : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift A) ⟶
      bounded (thetaSum f (Syn.shift N) (succ (Syn.shift prime)) (succ (var 0)) (Syn.shift V)
        (Syn.shift k) (Syn.shift p) (Syn.shift x) (Syn.shift z)) (Syn.shift (C*scale P)) one)) :
    Γ ⊢[PRAAx] bounded (sum (originalBody f) A (originalData N prime zero V k p x z Hpow V w B)) (num 40*C) one :=
  direct_head_prefix_bound f P A A V C N prime k p x z Hpow w R B hP hA hV (le_refl A) seam phase thetaCaps

#print axioms direct_head_prefix_bound
#print axioms direct_head_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDirectHead
