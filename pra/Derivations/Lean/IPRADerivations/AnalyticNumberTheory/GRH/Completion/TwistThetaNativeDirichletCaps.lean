import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGridFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCoefficientPhaseTransfer

/-! Norm caps for the literal retained and Möbius coefficient samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletCaps

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded subst_bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GeneratedExponentTables (count subst_count)
open ChangedLevelCharacterSamples (sample)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody rawMobiusCharacterBody
  raw_character_at raw_mobius_character_at)
open TwistThetaCoefficientPhaseTransfer (nativeData subst_nativeData subst_phaseClock)
open TwistThetaOrdinaryAmplitudes (mobius_bounded)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonBudget (compactError compactDen)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightDirichletPrefix (amplitudeCap dirichletPrefix)
open TwistThetaRightGridFactor (native_grid_factor)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem literal_sample_cap (q o c s i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    Γ ⊢[PRAAx] bounded (sample q o c (succ i)) two one := by
  let U := unit (succ s)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have pay : Γ ⊢[PRAAx] le ((U+one)*one) (two*U) := by ipra_le! with [hU]
  exact bounded_radius_mono _ _ _ _ _ hU (le_refl one) pay
    (sample_bound q o c (succ i) (succ s) hq ho late)

/-- Both native signed and unsigned Dirichlet prefixes use the actual
raw character clock. The same cap holds at every live coefficient. -/
theorem selected_native_caps (Q o c s C : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) :
    let x := nativeData Q o c s
    Γ ⊢[PRAAx] amplitudeCap rawCharacterBody C x two ⋏ amplitudeCap rawMobiusCharacterBody C x two := by
  intro x
  have selected := selected_induces Q o hQ ho
  unfold induces at selected
  ipra_rcases selected as ⟨good, _, index, _⟩
  have hq := Common.pos_of_one_le good
  unfold amplitudeCap
  ipra_split
  · ipra_enter [_hi] with [hq, index, late] using [x, subst_nativeData, subst_bounded, subst_inst2, subst_count, subst_phaseClock]
    ipra_scope k sh Δ
    let q := conductor (sh Q) (sh o)
    let o := primitiveOrdinal (sh Q) (sh o)
    exact bound_congr (raw_character_at (Γ := Δ) q o (sh c) (sh s) k).eqSymm (.eqRefl _) (.eqRefl _)
      (literal_sample_cap q o (sh c) (sh s) k hq index late)
  · ipra_enter [_hi] with [hq, index, late] using [x, subst_nativeData, subst_bounded, subst_inst2, subst_count, subst_phaseClock]
    ipra_scope k sh Δ
    let q := conductor (sh Q) (sh o)
    let o := primitiveOrdinal (sh Q) (sh o)
    have cap := literal_sample_cap q o (sh c) (sh s) k hq index late
    exact bound_congr (raw_mobius_character_at (Γ := Δ) q o (sh c) (sh s) k).eqSymm (one_mul _) (.eqRefl _)
      (bounded_product_one_left (le_refl one) (mobius_bounded (succ k)) cap)

/-- Factor both literal native grids at the shared time mesh. The original
inducing ordinal, character clock, parity, and Möbius rows remain in the
finite Dirichlet prefixes. -/
theorem selected_native_grid_factors (Q o c s H C W E T d p q z r t w B R : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let V := E*fineStart C W
    let D := compactDen V r t p q
    let F := T*(E*E)
    let A := (E*E+T)*D+compactError C E T V R r t p q z*F
    let x := nativeData Q o c s
    let j := thetaParity Q o
    let G := compactQuadrature C W E T V j q z t w B
    let near (f : PTm 2) := distanceBounded (originGrid f gridPhase H C d V j p x z (gridData r w B V))
      (qmul G (dirichletPrefix f C d x r w B)) (C*(two*A)) (F*D)
    Γ ⊢[PRAAx] near rawCharacterBody ⋏ near rawMobiusCharacterBody := by
  intro V D F A x j G near
  have caps := selected_native_caps Q o c s C hQ ho late
  have hj := theta_parity_le_one (Γ := Γ) Q o
  exact .andI
    (native_grid_factor rawCharacterBody H C W E T d j p q x z r t w B R two
      hW hE hT hH hs hj hw mesh caps.andE₁)
    (native_grid_factor rawMobiusCharacterBody H C W E T d j p q x z r t w B R two
      hW hE hT hH hs hj hw mesh caps.andE₂)

#print axioms selected_native_caps
#print axioms selected_native_grid_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletCaps
