import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalGaussian
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.Folded.GaussianGammaFoldedApproximantBalance
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-! Factor the literal later reciprocal Gaussian name by the literal
earlier name and the exponential of the small named square increment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianShiftIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianRadiusExponentialName (input)
open GaussianExponentialRadiusIndependence (input_widen independent_radii_proper)
open TwistThetaOriginalGaussian (weightF weightData negative_equivalence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev piBound (x : PTm n) : PTm n := GaussianNameBounds.U GaussianGammaHalfPiName.nameF x

abbrev argumentF := GaussianPiRationalScale.nameF
abbrev signedExpF := GaussianRadiusExponentialName.nameF argumentF

def argument (s : Bool) (A B x : PTm n) : PTm n := GaussianPiRationalScale.data s A B A x
def radius (A x : PTm n) : PTm n := A*piBound x+two
def signedExpData (s : Bool) (A B x : PTm n) : PTm n :=
  GaussianRadiusExponentialName.data (radius A x) (argument s A B x)

def squareIncrement (A E : PTm n) : PTm n := E*(two*A+E)

ipra_subst argument
ipra_subst radius [GaussianNameBounds.subst_U]
ipra_subst signedExpData
ipra_subst squareIncrement

private theorem room (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] le A (A*B) :=
  le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A hB)

theorem signed_input (s : Bool) (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] input argumentF (radius A x) (argument s A B x) :=
  input_widen _ _ _ _ (GaussianPiRationalScale.exponential_input s A B A x hB (room A B hB))
    (le_add_right _ _)

private theorem same_scale (s : Bool) (A B R x : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hR : Γ ⊢[PRAAx] le A (R*B)) : Γ ⊢[PRAAx] crossEquivalent argumentF argumentF
      (argument s A B x) (GaussianPiRationalScale.data s A B R x) := by
  have small := GaussianPiRationalScale.ordinary s A B A x hB (room A B hB)
  have large := GaussianPiRationalScale.ordinary s A B R x hB hR
  exact cross_trans _ _ _ _ _ _ small (cross_symm _ _ _ _ large)

private theorem signed_sum (s : Bool) (A C B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent
      (multiplyF signedExpF signedExpF) signedExpF
      (multiplyData signedExpF signedExpF (signedExpData s A B x) (signedExpData s C B x))
      (signedExpData s (A+C) B x) := by
  have sumRoom := room (A+C) B hB
  have left := same_scale s A B (A+C) x hB (le_trans (le_add_right A C) sumRoom)
  have right := same_scale s C B (A+C) x hB (le_trans (le_add_left C A) sumRoom)
  have add := NameTactics.add_cross left right
  have exactSum := GaussianPiRationalScale.addition s A B C (A+C) x hB sumRoom
  exact GaussianGammaFoldedApproximantBalance.exponential_product_equivalent argumentF argumentF argumentF
    (radius A x) (radius C x) (radius (A+C) x) _ _ _
    (signed_input s A B x hB) (signed_input s C B x hB) (signed_input s (A+C) B x hB)
    (cross_trans _ _ _ _ _ _ add (cross_symm _ _ _ _ exactSum))

/-- The source reciprocal name equals the name with the signed pi
argument, at the source's actual squared input. -/
theorem weight_signed (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent weightF signedExpF (weightData A B x) (signedExpData true (A*A) (B*B) x) := by
  let U := A*A
  let V := B*B
  let R := radius U x
  let u := argument false U V x
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hB] using [V]
  have pf := signed_input false U V x hV
  have ng := GaussianExponentialInverse.negative_input argumentF R u pf
  have aligned := independent_radii_proper (negativeF argumentF) argumentF R R (negativeData u)
    (argument true U V x) ng (signed_input true U V x hV)
    (GaussianPiRationalScale.negation false U V U x hV (room U V hV))
  exact cross_trans _ _ _ _ _ _ (negative_equivalence A B x hB) aligned

/-- The original weight at A+E factors into the original weight at A
and the named negative exponential of pi times the added square. -/
theorem literal_shift_product (A E B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent weightF (multiplyF weightF signedExpF) (weightData (A+E) B x)
      (multiplyData weightF signedExpF (weightData A B x) (signedExpData true (squareIncrement A E) (B*B) x)) := by
  let G := squareIncrement A E
  let D := B*B
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hB] using [D]
  have sum := signed_sum true (A*A) G D x hD
  have parameter : Γ ⊢[PRAAx] signedExpData true (A*A+G) D x ≐ signedExpData true ((A+E)*(A+E)) D x := by
    ipra_congr (signedExpData true (var 0) (var 1) (var 2) : PTm 3)
      with [(by dsimp only [G, squareIncrement]; ipra_ring), .eqRefl D, .eqRefl x]
  have total := cross_data_congr _ _ _ _ _ _ (.eqRefl _) parameter sum
  have earlier := weight_signed A B x hB
  have later := weight_signed (A+E) B x hB
  have correction := GaussianRadiusExponentialName.name_regular argumentF (radius G x) (argument true G D x)
    (signed_input true G D x hD)
  have product := NameTactics.multiply_cross earlier (cross_refl signedExpF _ correction)
  exact cross_trans _ _ _ _ _ _ later (cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ product total))

#print axioms weight_signed
#print axioms literal_shift_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianShiftIdentity
