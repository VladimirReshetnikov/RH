import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurSqrtPiSquare
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierSquareMass

/-! The square of the actual one-dimensional whole-line Gaussian mass at
squared rational scale is π times the square of the reciprocal scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEvenMomentWholeLine (nameF original_literal_whole)
open GaussianFourierSquareMass (scaledF scaledData whole_mass_at_square)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaHalfSqrtValues (sqrtF sqrt_regular)
open GaussianGammaWeierstrassApproximant (constant_data_cross constant_product_cross)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (multiply_associative multiply_commutative)
open GaussianPositiveRationalLogarithm (fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_mass_square (a b x : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    let y := scaledData a b x
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scaledF scaledF)
      (multiplyF constantF GaussianGammaHalfPiName.nameF) (multiplyData scaledF scaledF y y)
      (multiplyData constantF GaussianGammaHalfPiName.nameF (fraction (b*b) (a*a)) x) := by
  intro y
  let c := constantF
  let s := sqrtF
  let r := fraction b a
  let R := fraction (b*b) (a*a)
  let z := multiplyData s c x r
  let s₂ := multiplyF s s
  let x₂ := multiplyData s s x x
  let c₂ := multiplyF c c
  let r₂ := multiplyData c c r r
  let g := multiplyF s scaledF
  let gx := multiplyData s scaledF x y
  let h := multiplyF scaledF s
  let hx := multiplyData scaledF s y x
  let i := multiplyF c s₂
  let ix := multiplyData c s₂ r x₂
  let j := multiplyF (multiplyF s c) s
  let jx := multiplyData (multiplyF s c) s z x
  have rc := constant_regular (Γ := Γ) r
  have rs := sqrt_regular (Γ := Γ) x
  have ry := multiply_fast c s r x rc rs
  have rz := multiply_fast s c x r rs rc
  have rx₂ := multiply_fast s s x x rs rs
  have as₁ := multiply_associative c s scaledF r x y rc rs ry
  have as₂ := multiply_associative s c s x r x rs rc rs
  have mid := multiply_cross (multiplyF s c) scaledF s s z y x x rz ry rs rs
    (multiply_commutative s c x r rs rc) (cross_refl _ _ rs)
  have as₃ := multiply_associative c s s r x x rc rs rs
  have hgi : Γ ⊢[PRAAx] crossEquivalent g i gx ix :=
    cross_trans g j i gx jx ix (cross_symm _ _ _ _ as₂) (cross_trans j h i jx hx ix mid as₃)
  have rg := multiply_fast s scaledF x y rs ry
  have ri := multiply_fast c s₂ r x₂ rc rx₂
  have step := multiply_cross c c g i r r gx ix rc rc rg ri (cross_refl _ _ rc) hgi
  have as₄ := multiply_associative c c s₂ r r x₂ rc rc rx₂
  have flatten := cross_trans _ _ _ _ _ _ as₁ (cross_trans _ _ _ _ _ _ step (cross_symm _ _ _ _ as₄))
  have prod := GaussianEulerDampedTimeRate.fraction_product b a b a ha ha
  have const := cross_trans _ _ _ _ _ _ (constant_product_cross r r) (constant_data_cross _ R prod)
  have target := multiply_cross c₂ constantF s₂ GaussianGammaHalfPiName.nameF r₂ R x₂ x
    (multiply_fast c c r r rc rc) (constant_regular R) rx₂ (GaussianGammaHalfPiName.name_regular x)
    const (TerminalSchurSqrtPiSquare.square_cross x)
  exact cross_trans _ _ _ _ _ _ flatten target

/-- The product of two original whole-line observations has the exact
π-scaled value of the two-real-coordinate Gaussian integral. -/
theorem whole_square (a b x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    let y := GaussianEvenMomentWholeLine.data zero (a*a) (b*b)
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF)
      (multiplyF constantF GaussianGammaHalfPiName.nameF) (multiplyData nameF nameF y y)
      (multiplyData constantF GaussianGammaHalfPiName.nameF (fraction (b*b) (a*a)) x) := by
  intro y
  let z := scaledData a b x
  let c := a*a
  let d := b*b
  have hc := Common.one_le_mul _ _ ha ha
  have hd := Common.one_le_mul _ _ hb hb
  have read := cross_trans _ _ _ _ _ _ (original_literal_whole zero c d hc hd)
    (whole_mass_at_square a b x ha hb)
  have hy := cross_trans _ _ _ _ _ _ read (cross_symm _ _ _ _ read)
  have hz : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN scaledF z :=
    multiply_fast _ _ _ _ (constant_regular (fraction b a)) (sqrt_regular x)
  have lift := multiply_cross nameF scaledF nameF scaledF y z y z hy hz hy hz read read
  exact cross_trans _ _ _ _ _ _ lift (scaled_mass_square a b x ha)

#print axioms whole_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMass
