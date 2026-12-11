import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelIntegralBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.EvalTactics

/-! Weighted finite refinement of a detector panel, using the literal
reciprocal-time norm at every fine rational sample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRefinedPanelQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalL1 (nonnegative_of_representation)
open RationalAlgebra (add_congr multiply_add multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add multiply multiply_monotone)
open RationalConvexClockRescale (fraction_rescale)
open RationalFiniteSum (sum sum_monotone termwiseLE term)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalSumConstants (constantBody sum_constant term_constant)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaDetectorGrid (panelCount harmonic_factor subst_panelCount)
open TwistThetaMarkedEnvelope (lower bracket subst_lower)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaPanelIntegralBound (panelMesh panelPrecision original_integrand_on_detector_panel
  original_longer_integrand_on_detector_panel)
open TwistThetaPanelSchedule (mesh precision slope)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refinementData (N prime U V R j p x z H : PTm n) : PTm n :=
  pairT (pairT N prime) (pairT (pairT U V) (pairT R (pairT (pairT j p) (pairT (pairT x z) H))))

def fineValue (f : PTm 2) (a N prime U V R j p x z H : PTm n) : PTm n :=
  let A := U*R+a
  let B := V*R
  lower (thetaSum f N (succ prime) A B j p x z) B A H

ipra_subst refinementData
ipra_subst fineValue [subst_thetaSum, subst_lower]
ipra_subst panelMesh [mesh, slope, rootScale, GaussianNameBounds.subst_U]
ipra_subst panelPrecision [precision, rootScale]
ipra_subst lowerSample [subst_inst2, TwistThetaMarkedEnvelope.subst_sampleData,
  TwistThetaOriginalCoefficients.subst_originalData]

def fineBody (f : PTm 2) : PTm 2 :=
  let d := var 1
  let candidate := fstT d
  let interval := fstT (sndT d)
  let refinement := sndT (sndT d)
  let clocks := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  fineValue f (var 0) (fstT candidate) (sndT candidate) (fstT interval) (sndT interval)
    (fstT refinement) (fstT clocks) (sndT clocks) (fstT (fstT input)) (sndT (fstT input)) (sndT input)

theorem fine_value_at (f : PTm 2) (a N prime U V R j p x z H : PTm n) :
    Γ ⊢[PRAAx] term (fineBody f) a (refinementData N prime U V R j p x z H) ≐
      fineValue f a N prime U V R j p x z H := by
  simp only [term, fineBody, inst2, refinementData, subst_fineValue, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp

def refinedPanel (f : PTm 2) (N prime U V R j p x z H : PTm n) : PTm n :=
  multiply (fraction one (V*R)) (sum (fineBody f) R (refinementData N prime U V R j p x z H))

theorem fine_panel_geometry (a U V R : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (hV : Γ ⊢[PRAAx] le one V) (hR : Γ ⊢[PRAAx] le one R) (ha : Γ ⊢[PRAAx] lt a R) :
    let A := U*R+a
    let B := V*R
    Γ ⊢[PRAAx] le one A ⋏ (le one B ⋏ (le (U*B) (A*V) ⋏ le (A*V) (succ U*B))) := by
  intro A B
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hU, hR] using [A]
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hV, hR] using [B]
  have left : Γ ⊢[PRAAx] le (U*B) (A*V) :=
    le_congr (by dsimp only [B]; ipra_ring) (.eqRefl _) (mul_le_mul_right V (le_add_right (U*R) a))
  have right : Γ ⊢[PRAAx] le (A*V) (succ U*B) := by
    have leR := add_le_add_left (U*R) (le_of_lt ha)
    exact le_congr (.eqRefl _) ((congrMul (succ_mul U R) (.eqRefl V)).eqSymm.eqTrans
      (by dsimp only [B]; ipra_ring)) (mul_le_mul_right V leR)
  exact .andI hA (.andI hB (.andI left right))

private theorem fine_value_bound (f : PTm 2) (a N T K panel prime R j p q x z H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (inside : Γ ⊢[PRAAx] lt panel (panelCount K T)) (ha : Γ ⊢[PRAAx] lt a R)
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh N T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision N T) p) (clockQ : Γ ⊢[PRAAx] le (panelPrecision N T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let U := K+panel
    let V := T*K
    let old := lowerSample f N prime U V j q x z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (fineValue f a N prime U V R j p x z H)
      (add (multiply old (fraction V U)) (fraction one (num 2048))) := by
  intro U V old
  let A := U*R+a
  let B := V*R
  let t := thetaSum f N (succ prime) A B j p x z
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hK,hT] using [V]
  ipra_rcases (fine_panel_geometry a U V R hU hV hR ha) as ⟨hA, hB, left, right⟩
  exact original_integrand_on_detector_panel f N T K panel prime A B j p q x z _ hN hT hK hB inside left right
    meshPaid hj clockP clockQ coef (bracket t B A H hA hH).andE₂.andE₁

private theorem longer_fine_value_bound (f : PTm 2) (a L T K panel prime R j p q x z H : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (inside : Γ ⊢[PRAAx] lt panel (panelCount K T)) (ha : Γ ⊢[PRAAx] lt a R)
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p)
    (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff T+L) x) :
    let N := coefficientCutoff T
    let U := K+panel
    let V := T*K
    let old := lowerSample f N prime U V j q x z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (fineValue f a (N+L) prime U V R j p x z H)
      (add (multiply old (fraction V U)) (fraction one (num 2048))) := by
  intro N U V old
  let A := U*R+a
  let B := V*R
  let t := thetaSum f (N+L) (succ prime) A B j p x z
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hK,hT] using [V]
  ipra_rcases (fine_panel_geometry a U V R hU hV hR ha) as ⟨hA, hB, left, right⟩
  exact original_longer_integrand_on_detector_panel f L T K panel prime A B j p q x z _ hT hK hB inside left right
    meshPaid hj clockP clockQ coef (bracket t B A H hA hH).andE₂.andE₁

private theorem cancel_refined_weight (V R c : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] multiply (fraction one (V*R)) (multiply c (fraction R one)) ≐ multiply (fraction one V) c := by
  have hD : Γ ⊢[PRAAx] le one (V*R) := by ipra_pos with [hV, hR]
  have rearrange := (multiply_associative (Γ := Γ) (fraction one (V*R)) c (fraction R one)).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
  have split := (fraction_multiply one (V*R) R one hD (le_refl one)).eqTrans
    (fraction_congr (.eqRefl _) (Common.mul_one_right _))
  have cancel := fraction_rescale one V R hV hR
  exact rearrange.eqTrans ((multiply_congr (.eqRefl _) (split.eqTrans cancel)).eqTrans (multiply_commutative _ _))

theorem refined_panel_from_order (f : PTm 2) (M prime U V R j p x z H detector E : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hR : Γ ⊢[PRAAx] le one R)
    (hE : Γ ⊢[PRAAx] le one E)
    (each : Γ ⊢[PRAAx] termwiseLE (fineBody f) constantBody R
      (refinementData M prime U V R j p x z H)
      (add (multiply detector (fraction V U)) (fraction one E))) :
    Γ ⊢[PRAAx] rationalLE (refinedPanel f M prime U V R j p x z H)
      (add (multiply (fraction one U) detector) (fraction one (E*V))) := by
  let e : PTm n := fraction one E
  let bound := add (multiply detector (fraction V U)) e
  have hD : Γ ⊢[PRAAx] le one (V*R) := by ipra_pos with [hV, hR]
  have sign := nonnegative_of_representation (fraction one (V*R)) one (V*R) hD (fraction_represents _ _ hD)
  have eachSum := sum_monotone _ _ _ _ _ each
  have weighted := multiply_monotone (fraction one (V*R)) _ _ sign eachSum
  have const := sum_constant (Γ := Γ) R bound (RationalArithmetic.add_guard _ _)
  have scaled := (multiply_congr (.eqRefl (fraction one (V*R))) const).eqTrans
    ((cancel_refined_weight V R bound hV hR).eqTrans (multiply_add _ _ _))
  have scaleRead := (fraction_multiply one V V U hV hU).eqTrans
    ((fraction_congr (.eqRefl _) (mul_comm V U)).eqTrans (fraction_rescale one U V hU hV))
  have detectorRead := (multiply_congr (Γ := Γ) (.eqRefl _) (multiply_commutative detector (fraction V U))).eqTrans
    ((multiply_associative (fraction one V) (fraction V U) detector).eqSymm.eqTrans
      (multiply_congr scaleRead (.eqRefl detector)))
  have errorRead : Γ ⊢[PRAAx] multiply (fraction one V) e ≐ fraction one (E*V) :=
    (fraction_multiply one V one E hV hE).eqTrans
      (fraction_congr (one_mul one) (mul_comm V E))
  exact rationalLE_congr (.eqRefl _) (scaled.eqTrans (add_congr detectorRead errorRead)) weighted

/-- Every uniform refinement of one detector panel, using computed
lower observations of the literal integrand, is bounded by the detector
panel value plus `1/(2048*T*K)`. -/
theorem refined_panel_upper (f : PTm 2) (N T K panel prime R j p q x z H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (inside : Γ ⊢[PRAAx] lt panel (panelCount K T))
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh N T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision N T) p) (clockQ : Γ ⊢[PRAAx] le (panelPrecision N T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let U := K+panel
    let V := T*K
    let detector := lowerSample f N prime U V j q x z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (refinedPanel f N prime U V R j p x z H)
      (add (multiply (fraction one U) detector) (fraction one (num 2048*V))) := by
  intro U V detector
  let data := refinementData N prime U V R j p x z H
  let e : PTm n := fraction one (num 2048)
  let bound := add (multiply detector (fraction V U)) e
  have each : Γ ⊢[PRAAx] termwiseLE (fineBody f) constantBody R data bound := by
    unfold termwiseLE
    ipra_enter [ha] with [hN, hT, hK, hR, hH, inside, meshPaid, hj, clockP, clockQ, coef]
      using [subst_refinementData, subst_panelCount, subst_panelMesh, subst_panelPrecision, subst_unitAmplitudes,
        subst_lowerSample, RationalArithmetic.subst_add, RationalArithmetic.subst_multiply,
        GaussianEuclideanDistanceName.subst_fraction, data, U, V, e, bound, detector, rootScale]
    let sh (w : PTm n) := Syn.shift w
    let a : PTm (n+1) := var 0
    simp only [term_constant]
    have read := fine_value_at (Γ := lt a (sh R) :: Γ.map Fm.shift) f a (sh N) (sh prime) (sh K+sh panel)
      (sh T*sh K) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    exact rationalLE_congr read.eqSymm (.eqRefl _)
      (fine_value_bound f a (sh N) (sh T) (sh K) (sh panel) (sh prime) (sh R) (sh j) (sh p) (sh q) (sh x) (sh z) (sh H)
        hN hT hK hR hH inside ha meshPaid hj clockP clockQ coef)
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT,hK] using [V]
  exact refined_panel_from_order f _ prime U V R j p x z H detector (num 2048) hU hV hR (by ipra_pos) each

/-- The same weighted panel estimate holds at every longer coefficient cutoff. -/
theorem longer_refined_panel_upper (f : PTm 2) (L T K panel prime R j p q x z H : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (inside : Γ ⊢[PRAAx] lt panel (panelCount K T))
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p) (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff T+L) x) :
    let N := coefficientCutoff T
    let U := K+panel
    let V := T*K
    let detector := lowerSample f N prime U V j q x z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (refinedPanel f (N+L) prime U V R j p x z H)
      (add (multiply (fraction one U) detector) (fraction one (num 2048*V))) := by
  intro N U V detector
  let data := refinementData (N+L) prime U V R j p x z H
  let e : PTm n := fraction one (num 2048)
  let bound := add (multiply detector (fraction V U)) e
  have each : Γ ⊢[PRAAx] termwiseLE (fineBody f) constantBody R data bound := by
    unfold termwiseLE
    ipra_enter [ha] with [hT, hK, hR, hH, inside, meshPaid, hj, clockP, clockQ, coef]
      using [subst_refinementData, subst_panelCount, subst_panelMesh, subst_panelPrecision, subst_unitAmplitudes,
        subst_lowerSample, RationalArithmetic.subst_add, RationalArithmetic.subst_multiply,
        GaussianEuclideanDistanceName.subst_fraction, data, N, U, V, e, bound, detector, coefficientCutoff, rootScale]
    let sh (w : PTm n) := Syn.shift w
    let a : PTm (n+1) := var 0
    simp only [term_constant]
    have read := fine_value_at (Γ := lt a (sh R) :: Γ.map Fm.shift) f a (coefficientCutoff (sh T)+sh L) (sh prime) (sh K+sh panel)
      (sh T*sh K) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    exact rationalLE_congr read.eqSymm (.eqRefl _)
      (longer_fine_value_bound f a (sh L) (sh T) (sh K) (sh panel) (sh prime) (sh R) (sh j) (sh p) (sh q) (sh x) (sh z) (sh H)
        hT hK hR hH inside ha meshPaid hj clockP clockQ coef)
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT,hK] using [V]
  exact refined_panel_from_order f _ prime U V R j p x z H detector (num 2048) hU hV hR (by ipra_pos) each

#print axioms refined_panel_upper
#print axioms longer_refined_panel_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRefinedPanelQuadrature
