import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowPanel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics

/-! The compact part of the original strip mollifier ends at the exact
initial prefix of the detector mesh, with its norm controlled by the
full detector score. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction fraction_order)
open GaussianRationalFiniteSum renaming sum → gaussianSum
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalSumMajorant (majorized termsMajorized sum_majorized majorized_congr)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNonnegativeFiniteSums (product_nonnegative sum_nonnegative prefix_le)
open RationalNonnegativePowers (fraction_multiply fraction_congr)
open RationalNormalForm (normalize_well_formed)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody sum_constant term_constant)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaLeftMellinGrid (gridBody gridData subst_gridData grid_panel_at bounded_from_majorant)
open TwistThetaRefinedGridQuadrature (refinedGrid refinedGridBody refined_grid_term)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData fineBody fine_value_at refinedPanel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowCount (K T : PTm n) : PTm n := monus T one*K
ipra_subst lowCount

/-- The low prefix ends exactly at time one and is included in the full detector mesh. -/
theorem low_count_endpoint (K T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] (K+lowCount K T ≐ T*K) ⋏ le (lowCount K T) (panelCount K T) := by
  have endpoint : Γ ⊢[PRAAx] K+lowCount K T ≐ (one+monus T one)*K := by unfold lowCount; ipra_ring
  have enlarge : Γ ⊢[PRAAx] le T (num 16*T) := by ipra_le!
  have full := eq_add_of_le (le_trans hT enlarge)
  have included : Γ ⊢[PRAAx] le (monus T one) (monus (num 16*T) one) :=
    Order.monus_le_of_le_add (le_congr (.eqRefl T) full enlarge)
  exact .andI (endpoint.eqTrans (congrMul (eq_add_of_le hT).eqSymm (.eqRefl K))) (mul_le_mul_right K included)

def lowGrid (f : PTm 2) (N prime K T R j p x z H w B : PTm n) : PTm n :=
  gaussianSum (gridBody f) (lowCount K T) (gridData N prime K T R j p x z H w B)

private theorem panel_nonnegative (f : PTm 2) (N prime U V R j p x z H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegative (refinedPanel f N prime U V R j p x z H) := by
  have scale : Γ ⊢[PRAAx] nonnegative (fraction one (V*R)) :=
    fraction_order zero one one (V*R) (le_refl one) (positive_product _ _ hV hR) (by ipra_le!)
  apply product_nonnegative _ _ scale
  apply sum_nonnegative
  unfold nonnegativeRows
  ipra_enter [_hi] with [hU,hR,hH] using [subst_refinementData]
  ipra_scope i sh Δ shifting [N,prime,U,V,R,j,p,x,z,H]
  let a := U'*R'+i
  let b := V'*R'
  have ha : Δ ⊢[PRAAx] le one a := le_trans (positive_product _ _ hU hR) (le_add_right (U'*R') i)
  have lower := (TwistThetaMarkedEnvelope.bracket (TwistThetaOriginalTruncation.thetaSum f N' (succ prime') a b j' p' x' z')
    b a H' ha hH).andE₁
  exact rationalLE_congr (.eqRefl _) (fine_value_at f i N' prime' U' V' R' j' p' x' z' H').eqSymm lower

private theorem nonnegative_grid_rows (f : PTm 2) (N prime K T R j p x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegativeRows (refinedGridBody f) (panelCount K T) (refinementData N prime K T R j p x z H) := by
  unfold nonnegativeRows
  ipra_enter [_hi] with [hK,hT,hR,hH] using [subst_panelCount, subst_refinementData]
  ipra_scope i sh Δ shifting [N,prime,K,T,R,j,p,x,z,H]
  have hU := le_trans hK (le_add_right K' i)
  have hV := positive_product _ _ hT hK
  exact rationalLE_congr (.eqRefl _) (refined_grid_term f i N' prime' K' T' R' j' p' x' z' H').eqSymm
    (panel_nonnegative f N' prime' (K'+i) (T'*K') R' j' p' x' z' H' hU hV hR hH)

/-- The detector's original refined score consists of nonnegative panels. -/
theorem refined_grid_nonnegative (f : PTm 2) (N prime K T R j p x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegative (refinedGrid f N prime K T R j p x z H) :=
  sum_nonnegative _ _ _ (nonnegative_grid_rows f N prime K T R j p x z H hK hT hR hH)

private theorem prefix_score_le (f : PTm 2) (N prime K T R j p x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rationalLE
      (RationalFiniteSum.sum (refinedGridBody f) (lowCount K T) (refinementData N prime K T R j p x z H))
      (refinedGrid f N prime K T R j p x z H) :=
  prefix_le _ _ _ _ (low_count_endpoint K T hT).andE₂
    (nonnegative_grid_rows f N prime K T R j p x z H hK hT hR hH)

/-- The literal low-time sum has the same initial prefix of the original
scalar grid as its majorant, with the exact sum of the panel allowances. -/
theorem low_grid_majorized (f : PTm 2) (N prime K T R j p x z H w W B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (hH : Γ ⊢[PRAAx] le one H)
    (hZ : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w W B two) :
    Γ ⊢[PRAAx] majorized (lowGrid f N prime K T R j p x z H w B)
      (add (RationalFiniteSum.sum (refinedGridBody f) (lowCount K T) (refinementData N prime K T R j p x z H))
        (fraction (two*lowCount K T) ((T*K)*H))) := by
  let P := lowCount K T
  let D := (T*K)*H
  let ε := fraction two D
  let d := refinementData N prime K T R j p x z H
  let s := gridData N prime K T R j p x z H w B
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hT,hK,hH] using [D]
  have endPoint := (low_count_endpoint K T hT).andE₁
  have each : Γ ⊢[PRAAx] termsMajorized (gridBody f) (addedBody (refinedGridBody f) constantBody) P s (pairT d ε) := by
    unfold termsMajorized
    ipra_enter [inside] with [hN,hK,hT,hR,hj,coef,hH,hZ,endPoint]
      using [P,D,ε,d,s,subst_lowCount,subst_fraction,subst_refinementData,subst_gridData,subst_unitAmplitudes,
        GaussianEulerLowerPowerCoefficients.subst_source]
    ipra_scope i sh Δ shifting [N,prime,K,T,R,j,p,x,z,H,w,W,B]
    let data := refinementData N' prime' K' T' R' j' p' x' z' H'
    let e := fraction two ((T'*K')*H')
    have time := le_congr (add_succ K' i) endPoint (add_le_add_left K' inside)
    have panel := TwistThetaStripMollifierLowPanel.low_panel_majorized f N' prime' K' T' i R' j' p' x' z' H' w' W' B'
      hN hK hT hR hj coef hH time hZ
    have scalar := (added_term (Γ := Δ) (refinedGridBody f) constantBody i data e).eqTrans
      (add_congr (refined_grid_term f i N' prime' K' T' R' j' p' x' z' H') (by rw [term_constant]; exact .eqRefl e))
    exact majorized_congr (grid_panel_at f i N' prime' K' T' R' j' p' x' z' H' w' B').eqSymm scalar.eqSymm panel
  have rounding := (sum_constant P ε (normalize_well_formed _ _ hD)).eqTrans
    ((fraction_multiply two D P one hD (le_refl one)).eqTrans
      (fraction_congr (.eqRefl _) (Common.mul_one_right D)))
  exact majorized_congr (.eqRefl _)
    ((sum_additive (refinedGridBody f) constantBody P d ε).eqTrans (add_congr (.eqRefl _) rounding))
    (sum_majorized _ _ _ _ _ each)

/-- A paid bound on the full detector score yields the same bound on the
literal compact portion of the native strip mollifier. -/
theorem low_grid_bound (f : PTm 2) (N prime K T R j p x z H w W B A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (hH : Γ ⊢[PRAAx] le one H)
    (hZ : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w W B two)
    (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] rationalLE (add (refinedGrid f N prime K T R j p x z H) (fraction two H)) (fraction A D)) :
    Γ ⊢[PRAAx] bounded (lowGrid f N prime K T R j p x z H w B) A D := by
  have hV := positive_product _ _ hT hK
  have hDen := positive_product _ _ hV hH
  have count := Common.monus_le_self (Γ := Γ) T one
  have rounding := fraction_order (two*lowCount K T) ((T*K)*H) two H hDen hH
    (le_congr (by unfold lowCount; ipra_ring) (by ipra_ring) (mul_le_mul_right (two*K*H) count))
  have joined := add_monotone _ _ _ _ (prefix_score_le f N prime K T R j p x z H hK hT hR hH) rounding
  exact bounded_from_majorant _ _ A D hD (low_grid_majorized f N prime K T R j p x z H w W B hN hK hT hR hj coef hH hZ)
    (transitive joined cap)

#print axioms low_count_endpoint
#print axioms low_grid_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowGrid
