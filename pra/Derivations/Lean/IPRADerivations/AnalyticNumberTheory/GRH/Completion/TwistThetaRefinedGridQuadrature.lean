import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRefinedPanelQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! The uniform finite refinement of the whole original theta grid,
compared with the literal rational score for one candidate and series. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRefinedGridQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open GaussianRationalFubini (rowBody row_entry)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply)
open RationalFiniteFubini (row)
open RationalFiniteSum (sum sum_monotone termwiseLE term)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody sum_constant term_constant)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaDetectorFubini (weightedEntries weighted_entry_at)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaDetectorSamples (gridData subst_gridData harmonicWeight harmonic_weight_at samplePanels sample_panel_at)
open TwistThetaPanelIntegralBound (panelMesh panelPrecision)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData refinedPanel refined_panel_upper longer_refined_panel_upper
  subst_panelMesh subst_panelPrecision)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst refinedPanel [subst_refinementData, RationalFiniteSum.subst_sum, RationalArithmetic.subst_multiply]

def refinedGridBody (f : PTm 2) : PTm 2 :=
  let d := var 1
  let candidate := fstT d
  let grid := fstT (sndT d)
  let refinement := sndT (sndT d)
  let clocks := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  let K := fstT grid
  let T := sndT grid
  refinedPanel f (fstT candidate) (sndT candidate) (K+var 0) (T*K)
    (fstT refinement) (fstT clocks) (sndT clocks) (fstT (fstT input)) (sndT (fstT input)) (sndT input)

theorem refined_grid_term (f : PTm 2) (a N prime K T R j p x z H : PTm n) :
    Γ ⊢[PRAAx] term (refinedGridBody f) a (refinementData N prime K T R j p x z H) ≐
      refinedPanel f N prime (K+a) (T*K) R j p x z H := by
  simp only [term, refinedGridBody, inst2, refinementData, subst_refinedPanel, subst_fstT, subst_sndT, Syn.subst_var,
    PTm.subst_add, PTm.subst_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp

def refinedGrid (f : PTm 2) (N prime K T R j p x z H : PTm n) : PTm n :=
  sum (refinedGridBody f) (panelCount K T) (refinementData N prime K T R j p x z H)

theorem coarse_term (f : PTm 2) (a N prime K T j p x z : PTm n) :
    let d := gridData N K T j p x z (rootScale T)
    let U := K+a
    let V := T*K
    Γ ⊢[PRAAx] term (rowBody (weightedEntries (samplePanels f) harmonicWeight)) a (pairT prime d) ≐
      multiply (fraction one U) (lowerSample f N prime U V j p x z (rootScale T)) := by
  intro d U V
  refine (row_entry (weightedEntries (samplePanels f) harmonicWeight) prime a d).eqTrans ?_
  rw [weighted_entry_at]
  exact multiply_congr (harmonic_weight_at a N K T j p x z (rootScale T))
    (sample_panel_at f prime a N K T j p x z (rootScale T))

theorem refined_grid_from_order (f g : PTm 2) (N M K T prime R j p q x y z H E J : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hE : Γ ⊢[PRAAx] le one E) (hJ : Γ ⊢[PRAAx] le one J)
    (budget : Γ ⊢[PRAAx] le (num 16*J) E)
    (each : Γ ⊢[PRAAx] termwiseLE (refinedGridBody f)
      (addedBody (rowBody (weightedEntries (samplePanels g) harmonicWeight)) constantBody) (panelCount K T)
      (refinementData M prime K T R j p x z H)
      (pairT (pairT prime (gridData N K T j q y z (rootScale T))) (fraction one (E*(T*K))))) :
    Γ ⊢[PRAAx] rationalLE (refinedGrid f M prime K T R j p x z H)
      (add (row (weightedEntries (samplePanels g) harmonicWeight) prime (panelCount K T)
        (gridData N K T j q y z (rootScale T))) (fraction one J)) := by
  let P := panelCount K T
  let D := E*(T*K)
  let ε := fraction one D
  let coarse := pairT prime (gridData N K T j q y z (rootScale T))
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hK, hT,hE] using [D]
  have summed := sum_monotone _ _ _ _ _ each
  have count : Γ ⊢[PRAAx] le P (num 16*T*K) := mul_le_mul_right K (Common.monus_le_self _ _)
  have amount : Γ ⊢[PRAAx] le (J*P) ((num 16*J)*(T*K)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left J count)
  have paid : Γ ⊢[PRAAx] le (J*P) (one*D) := le_trans amount
    (le_congr (.eqRefl _) (one_mul D).eqSymm (mul_le_mul_right (T*K) budget))
  have errorRead := (sum_constant P ε (normalize_well_formed _ _ hD)).eqTrans
    ((fraction_multiply one D P one hD (le_refl one)).eqTrans (fraction_congr (one_mul P) (Common.mul_one_right D)))
  have error := rationalLE_congr errorRead.eqSymm (.eqRefl _)
    (fraction_order P D one J hD hJ paid)
  exact transitive (rationalLE_congr (.eqRefl _) (sum_additive _ _ P coarse ε) summed)
    (add_monotone _ _ _ _ (reflexive _) error)

/-- At every positive uniform refinement, integrating the original computed
reciprocal-time norm samples over `[1/T,16]` costs the literal left detector
score and at most `1/128` for this series. -/
theorem original_refined_grid_upper (f : PTm 2) (N K T prime R j p q x z H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh N T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision N T) p) (clockQ : Γ ⊢[PRAAx] le (panelPrecision N T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let data := gridData N K T j q x z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (refinedGrid f N prime K T R j p x z H)
      (add (row (weightedEntries (samplePanels f) harmonicWeight) prime (panelCount K T) data) (fraction one (num 128))) := by
  intro data
  let c := rowBody (weightedEntries (samplePanels f) harmonicWeight)
  let P := panelCount K T
  let D := num 2048*(T*K)
  let ε := fraction one D
  let fine := refinementData N prime K T R j p x z H
  let coarse := pairT prime data
  have each : Γ ⊢[PRAAx] termwiseLE (refinedGridBody f) (addedBody c constantBody) P fine (pairT coarse ε) := by
    unfold termwiseLE
    ipra_enter [hi] with [hN, hK, hT, hR, hH, meshPaid, hj, clockP, clockQ, coef]
      using [subst_panelCount, subst_panelMesh, subst_panelPrecision, subst_unitAmplitudes, subst_refinementData,
        subst_gridData, subst_fraction, data, coarse, fine, D, ε, P, rootScale]
    let sh (w : PTm n) := Syn.shift w
    let a : PTm (n+1) := var 0
    let Δ := lt a (panelCount (sh K) (sh T)) :: Γ.map Fm.shift
    let ε' := fraction one (num 2048*(sh T*sh K))
    let data' := gridData (sh N) (sh K) (sh T) (sh j) (sh q) (sh x) (sh z) (rootScale (sh T))
    have lhs := refined_grid_term (Γ := Δ) f a (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    have rhs := (added_term (Γ := Δ) c constantBody a (pairT (sh prime) data') ε').eqTrans
      (add_congr (coarse_term f a (sh N) (sh prime) (sh K) (sh T) (sh j) (sh q) (sh x) (sh z)) (by rw [term_constant]; exact .eqRefl _))
    exact rationalLE_congr lhs.eqSymm rhs.eqSymm
      (refined_panel_upper f (sh N) (sh T) (sh K) a (sh prime) (sh R) (sh j) (sh p) (sh q) (sh x) (sh z) (sh H)
        hN hT hK hR hH hi meshPaid hj clockP clockQ coef)
  exact refined_grid_from_order f f N N K T prime R j p q x x z H (num 2048) (num 128) hK hT
    (by ipra_pos) (by ipra_pos) (by ipra_le!) each

/-- Uniformly in the refinement factor and the appended theta cutoff. -/
theorem original_longer_refined_grid_upper (f : PTm 2) (L K T prime R j p q x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh (coefficientCutoff T) T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) p) (clockQ : Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff T) T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff T+L) x) :
    let N := coefficientCutoff T
    let data := gridData N K T j q x z (rootScale T)
    Γ ⊢[PRAAx] rationalLE (refinedGrid f (N+L) prime K T R j p x z H)
      (add (row (weightedEntries (samplePanels f) harmonicWeight) prime (panelCount K T) data) (fraction one (num 128))) := by
  intro N data
  let c := rowBody (weightedEntries (samplePanels f) harmonicWeight)
  let P := panelCount K T
  let D := num 2048*(T*K)
  let ε := fraction one D
  let fine := refinementData (N+L) prime K T R j p x z H
  let coarse := pairT prime data
  have each : Γ ⊢[PRAAx] termwiseLE (refinedGridBody f) (addedBody c constantBody) P fine (pairT coarse ε) := by
    unfold termwiseLE
    ipra_enter [hi] with [hK, hT, hR, hH, meshPaid, hj, clockP, clockQ, coef]
      using [subst_panelCount, subst_panelMesh, subst_panelPrecision, subst_unitAmplitudes, subst_refinementData,
        subst_gridData, subst_fraction, data, coarse, fine, D, ε, P, N, coefficientCutoff, rootScale]
    let sh (w : PTm n) := Syn.shift w
    let a : PTm (n+1) := var 0
    let Δ := lt a (panelCount (sh K) (sh T)) :: Γ.map Fm.shift
    let ε' := fraction one (num 2048*(sh T*sh K))
    let data' := gridData (coefficientCutoff (sh T)) (sh K) (sh T) (sh j) (sh q) (sh x) (sh z) (rootScale (sh T))
    have lhs := refined_grid_term (Γ := Δ) f a (coefficientCutoff (sh T)+sh L) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H)
    have rhs := (added_term (Γ := Δ) c constantBody a (pairT (sh prime) data') ε').eqTrans
      (add_congr (coarse_term f a (coefficientCutoff (sh T)) (sh prime) (sh K) (sh T) (sh j) (sh q) (sh x) (sh z)) (by rw [term_constant]; exact .eqRefl _))
    exact rationalLE_congr lhs.eqSymm rhs.eqSymm
      (longer_refined_panel_upper f (sh L) (sh T) (sh K) a (sh prime) (sh R) (sh j) (sh p) (sh q) (sh x) (sh z) (sh H)
        hT hK hR hH hi meshPaid hj clockP clockQ coef)
  exact refined_grid_from_order f f N (N+L) K T prime R j p q x x z H (num 2048) (num 128) hK hT
    (by ipra_pos) (by ipra_pos) (by ipra_le!) each

#print axioms original_refined_grid_upper
#print axioms original_longer_refined_grid_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRefinedGridQuadrature
