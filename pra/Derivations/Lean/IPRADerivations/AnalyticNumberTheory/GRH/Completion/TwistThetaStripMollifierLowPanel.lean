import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPanel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierLowCell
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics

/-! The actual low-time strip panel is bounded on the exact detector mesh
and at the original shared power clock. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowPanel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalHorner (positive_product)
open GaussianRationalSumMajorant (majorized majorized_congr termsMajorized)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalSumAdditivity (addedBody added_term)
open RationalSumConstants (constantBody term_constant)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision fineCell fine_cell_support fine_power_clock_paid)
open TwistThetaLeftMellinPanel (panelBody panelData panelIntegral subst_panelData panel_cell_at majorized_of_cells)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData fineBody fineValue fine_value_at refinedPanel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fine_low_cell (f : PTm 2) (i N prime K T panel R j p x z H w W B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (hH : Γ ⊢[PRAAx] le one H)
    (hu : Γ ⊢[PRAAx] le (succ (K+panel)) (T*K))
    (hZ : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w W B two) :
    let U := K+panel
    let V := T*K
    Γ ⊢[PRAAx] majorized (fineCell f i N prime U V R j p x z H T w B)
      (add (fineValue f i N prime U V R j p x z H) (fraction two H)) := by
  intro U V
  let a := U*R+i
  let b := V*R
  let v := thetaSum f N (succ prime) a b j p x z
  let A := thetaRadius T
  let k := powerPrecision T H
  ipra_rcases (fine_cell_support f i N prime K T panel R j p x z hN hK hT hR hi hj coef) as ⟨ha, hb, cap⟩
  have cellEnd : Γ ⊢[PRAAx] le a (succ U*R) :=
    le_congr (.eqRefl a) (by ipra_ring) (add_le_add_left (U*R) (le_trans (le_succ_self i) hi))
  have below : Γ ⊢[PRAAx] le a b := le_trans cellEnd (mul_le_mul_right R hu)
  have source : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source w W B two a b :=
    .andI hZ (.andI (.andI ha hb) below)
  have extra : Γ ⊢[PRAAx] le ((A*A)*(H*H)) (two*(A*A)*(H*H)) := by ipra_le!
  have paid : Γ ⊢[PRAAx] le ((A*A)*(H*H)) ((one*one)*unit k) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_trans extra (fine_power_clock_paid T H))
  exact TwistThetaStripMollifierLowCell.low_cell_majorized v k w W B a b A one H
    source (le_refl one) cap hH paid

/-- An actual complex panel wholly below time one shares the detector's
original lower-envelope sum with an explicit root allowance. -/
theorem low_panel_majorized (f : PTm 2) (N prime K T panel R j p x z H w W B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) (hH : Γ ⊢[PRAAx] le one H)
    (hu : Γ ⊢[PRAAx] le (succ (K+panel)) (T*K))
    (hZ : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w W B two) :
    let U := K+panel
    let V := T*K
    Γ ⊢[PRAAx] majorized (panelIntegral f N prime U V R j p x z H T w B)
      (add (refinedPanel f N prime U V R j p x z H) (fraction two (V*H))) := by
  intro U V
  let d := refinementData N prime U V R j p x z H
  let s := panelData N prime U V R j p x z H T w B
  let ε := fraction two H
  have hV := positive_product _ _ hT hK
  apply majorized_of_cells f N prime U V R j p x z H T w B hV hR hH
  unfold termsMajorized
  ipra_enter [hi] with [hN, hK, hT, hR, hj, coef, hH, hu, hZ]
    using [s, d, ε, U, V, subst_panelData, subst_refinementData, subst_fraction, subst_unitAmplitudes,
      GaussianEulerLowerPowerCoefficients.subst_source]
  ipra_scope i sh Δ shifting [N,prime,K,T,panel,R,j,p,x,z,H,w,W,B]
  let u := K'+panel'
  let v := T'*K'
  let packet := refinementData N' prime' u v R' j' p' x' z' H'
  let e := fraction two H'
  have sample := fine_low_cell f i N' prime' K' T' panel' R' j' p' x' z' H' w' W' B'
    hN hK hT hR hi hj coef hH hu hZ
  have scalar := (added_term (Γ := Δ) (fineBody f) constantBody i packet e).eqTrans
    (add_congr (fine_value_at f i N' prime' u v R' j' p' x' z' H') (by rw [term_constant]; exact .eqRefl e))
  exact majorized_congr (panel_cell_at f i N' prime' u v R' j' p' x' z' H' T' w' B').eqSymm scalar.eqSymm sample

#print axioms low_panel_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowPanel
