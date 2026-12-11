import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightProductAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeReciprocalSchedule

/-! Apply the finite reciprocal error to both actual native right-edge observation grids. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightNativeProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces induces)
open TwistThetaCharacterAmplitudes (rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaNativeDirichletCaps (selected_native_grid_factors)
open TwistThetaNativeReciprocalSchedule (tailScale inverseClock coefficient_clock_paid native_rectangle_at_scale)
open TwistThetaNativeRectangleInverse (native_prefix_caps)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaRightCommonBudget (compactError compactDen)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (right_grid_product productError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the paid error scales, the literal native completed and full
Möbius grids satisfy the right boundary product comparison. -/
theorem native_right_product (Q o c s H C W E T d p q z r t w B R G M P U : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (hPhase : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (hC : Γ ⊢[PRAAx] le (tailScale P*tailScale P) C)
    (hClock : Γ ⊢[PRAAx] le (inverseClock C P) r)
    (gamma : Γ ⊢[PRAAx] distanceBounded
      (compactQuadrature C W E T (E*fineStart C W) (thetaParity Q o) q z t w B) G one P)
    (cap : Γ ⊢[PRAAx] bounded G M one)
    (gridPay : let V := E*fineStart C W
      let D := compactDen V r t p q
      let F := T*(E*E)
      let A := (E*E+T)*D+compactError C E T V R r t p q z*F
      Γ ⊢[PRAAx] le ((C*(two*A))*P) (F*D))
    (productPay : Γ ⊢[PRAAx] le (productError (num 8) M*U) (num 9*P)) :
    let V := E*fineStart C W
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r w B V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (originGrid rawCharacterBody gridPhase H C d V j p x z y)
        (originGrid rawMobiusCharacterBody gridPhase H C d V j p x z y)) (qmul G G) (num 9) U := by
  intro V j x y
  let D := compactDen V r t p q
  let F := T*(E*E)
  let a := conductor Q o
  let b := primitiveOrdinal Q o
  have induced := selected_induces Q o hQ ho
  unfold induces at induced
  ipra_rcases induced as ⟨positive, _, index, _⟩
  have ha := Common.pos_of_one_le positive
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hFact, hW, hE] using [V, fineStart]
  have hX := positive_product _ _ (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V)
      (by ipra_pos with [hV]))
  have hDen : Γ ⊢[PRAAx] le one (F*D) := by
    ipra_pos with [hT, hE, hV, hX, unit_positive (Γ := Γ) r] using [F, D, compactDen]
  have hScale : Γ ⊢[PRAAx] le one (tailScale P) := by ipra_pos with [hP] using [tailScale]
  have hCount := le_trans (positive_product _ _ hScale hScale) hC
  have factors := selected_native_grid_factors Q o c s H C W E T d p q z r t w B R
    hQ ho late hW hE hT hH hs hw mesh
  have caps := native_prefix_caps a b d c C r s w B ha index hPhase hs.andE₁ hw
    hCount (coefficient_clock_paid C P r hClock)
  have inverse := native_rectangle_at_scale a b d c C P r s w B ha index hd odd hPhase hs.andE₁ hw hP hC hClock
  have left := distance_radius_mono _ _ _ _ one P hDen hP
    (le_congr (.eqRefl _) (one_mul _).eqSymm gridPay) factors.andE₁
  have right := distance_radius_mono _ _ _ _ one P hDen hP
    (le_congr (.eqRefl _) (one_mul _).eqSymm gridPay) factors.andE₂
  exact distance_radius_mono _ _ _ _ _ _ hP hU productPay
    (right_grid_product _ _ _ _ _ _ _ _ _ hP caps.andE₁ caps.andE₂ cap left right gamma inverse)

#print axioms native_right_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightNativeProduct
