import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws

/-!
# Common-clock approximation for a four-factor Gaussian product

The original named product uses precision adjustment at every
multiplication. The exact product of the four samples taken at the
requested clock has an explicit distance bound from that observation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedQuadProductApproximation

open_ipra
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast)
open GaussianNameRingLaws (multiply_sample_error multiply_associative)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent cross_at cross_trans cross_symm)
open GaussianEuclideanDistanceName (pointCN)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def nextCost (f g : PR 2) (x y C : PTm n) : PTm n :=
  (multiplyModulus f g x y+one)+U g y*C
ipra_subst nextCost

private theorem next_error (f g : PR 2) (x y p a C : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] distanceBounded (ap2 f p x) a C (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (multiplyF f g) p (multiplyData f g x y))
      (qmul a (ap2 g p y)) (nextCost f g x y C) (unit p) := by
  let u := ap2 f p x
  let v := ap2 g p y
  have hp := unit_positive (Γ := Γ) p
  have namedError := multiply_sample_error f g x y p hf hg
  have factorError := distance_congr (qmul_commutative v u) (qmul_commutative v a)
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hp (sample_bound g y p hg) h)
  exact distance_triangle_same _ (qmul u v) _ _ _ _ hp namedError factorError

def nameF (f₁ f₂ f₃ f₄ : PR 2) : PR 2 := multiplyF (multiplyF (multiplyF f₁ f₂) f₃) f₄

def data (f₁ f₂ f₃ f₄ : PR 2) (x₁ x₂ x₃ x₄ : PTm n) : PTm n :=
  multiplyData (multiplyF (multiplyF f₁ f₂) f₃) f₄
    (multiplyData (multiplyF f₁ f₂) f₃ (multiplyData f₁ f₂ x₁ x₂) x₃) x₄

def cost (f₁ f₂ f₃ f₄ : PR 2) (x₁ x₂ x₃ x₄ : PTm n) : PTm n :=
  let f₁₂ := multiplyF f₁ f₂
  let x₁₂ := multiplyData f₁ f₂ x₁ x₂
  let f₁₂₃ := multiplyF f₁₂ f₃
  let x₁₂₃ := multiplyData f₁₂ f₃ x₁₂ x₃
  nextCost f₁₂₃ f₄ x₁₂₃ x₄ (nextCost f₁₂ f₃ x₁₂ x₃ (multiplyModulus f₁ f₂ x₁ x₂+one))
ipra_subst cost [subst_nextCost]

/-- Compare the named observation to exact left-associated multiplication of the same-clock observations. -/
theorem sample_error (f₁ f₂ f₃ f₄ : PR 2) (x₁ x₂ x₃ x₄ p : PTm n)
    (h₁ : Γ ⊢[PRAAx] pointCN f₁ x₁) (h₂ : Γ ⊢[PRAAx] pointCN f₂ x₂)
    (h₃ : Γ ⊢[PRAAx] pointCN f₃ x₃) (h₄ : Γ ⊢[PRAAx] pointCN f₄ x₄) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f₁ f₂ f₃ f₄) p (data f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄))
      (qmul (qmul (qmul (ap2 f₁ p x₁) (ap2 f₂ p x₂)) (ap2 f₃ p x₃)) (ap2 f₄ p x₄))
      (cost f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄) (unit p) := by
  let f₁₂ := multiplyF f₁ f₂
  let x₁₂ := multiplyData f₁ f₂ x₁ x₂
  let f₁₂₃ := multiplyF f₁₂ f₃
  let x₁₂₃ := multiplyData f₁₂ f₃ x₁₂ x₃
  have hp₁₂ := multiply_fast f₁ f₂ x₁ x₂ h₁ h₂
  have hp₁₂₃ := multiply_fast f₁₂ f₃ x₁₂ x₃ hp₁₂ h₃
  have h₁₂ := multiply_sample_error f₁ f₂ x₁ x₂ p h₁ h₂
  have h₁₂₃ := next_error f₁₂ f₃ x₁₂ x₃ p _ _ hp₁₂ h₃ h₁₂
  exact next_error f₁₂₃ f₄ x₁₂₃ x₄ p _ _ hp₁₂₃ h₄ h₁₂₃

def rightF (f₁ f₂ f₃ f₄ : PR 2) : PR 2 := multiplyF f₁ (multiplyF f₂ (multiplyF f₃ f₄))

def rightData (f₁ f₂ f₃ f₄ : PR 2) (x₁ x₂ x₃ x₄ : PTm n) : PTm n :=
  multiplyData f₁ (multiplyF f₂ (multiplyF f₃ f₄)) x₁
    (multiplyData f₂ (multiplyF f₃ f₄) x₂ (multiplyData f₃ f₄ x₃ x₄))

theorem associate (f₁ f₂ f₃ f₄ : PR 2) (x₁ x₂ x₃ x₄ : PTm n)
    (h₁ : Γ ⊢[PRAAx] pointCN f₁ x₁) (h₂ : Γ ⊢[PRAAx] pointCN f₂ x₂)
    (h₃ : Γ ⊢[PRAAx] pointCN f₃ x₃) (h₄ : Γ ⊢[PRAAx] pointCN f₄ x₄) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f₁ f₂ f₃ f₄) (rightF f₁ f₂ f₃ f₄)
      (data f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄) (rightData f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄) :=
  cross_trans _ _ _ _ _ _
    (multiply_associative (multiplyF f₁ f₂) f₃ f₄ _ _ _ (multiply_fast _ _ _ _ h₁ h₂) h₃ h₄)
    (multiply_associative f₁ f₂ (multiplyF f₃ f₄) _ _ _ h₁ h₂ (multiply_fast _ _ _ _ h₃ h₄))

/-- An equivalent named observation adds only two units to the common-clock error. -/
theorem sample_error_of_cross (f f₁ f₂ f₃ f₄ : PR 2) (x x₁ x₂ x₃ x₄ p : PTm n)
    (h₁ : Γ ⊢[PRAAx] pointCN f₁ x₁) (h₂ : Γ ⊢[PRAAx] pointCN f₂ x₂)
    (h₃ : Γ ⊢[PRAAx] pointCN f₃ x₃) (h₄ : Γ ⊢[PRAAx] pointCN f₄ x₄)
    (h : Γ ⊢[PRAAx] crossEquivalent f (rightF f₁ f₂ f₃ f₄) x (rightData f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 f p x)
      (qmul (qmul (qmul (ap2 f₁ p x₁) (ap2 f₂ p x₂)) (ap2 f₃ p x₃)) (ap2 f₄ p x₄))
      (two+cost f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄) (unit p) := by
  let F := nameF f₁ f₂ f₃ f₄
  let X := data f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄
  let U := unit p
  have hp : Γ ⊢[PRAAx] le one U := unit_positive p
  have left := cross_trans f _ F x _ X h
    (cross_symm F _ X _ (associate f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄))
  have read : Γ ⊢[PRAAx] distanceBounded (ap2 f p x) (ap2 F p X) (U+U) (U*U) := cross_at f F x X p p left
  have first := distance_radius_mono _ _ _ _ two U (positive_product U U hp hp) hp
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) read
  exact distance_triangle_same _ _ _ _ _ _ hp first (sample_error f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄ p h₁ h₂ h₃ h₄)

#print axioms sample_error_of_cross

end LeanProofs.IPRA.Analysis.GaussianNamedQuadProductApproximation
