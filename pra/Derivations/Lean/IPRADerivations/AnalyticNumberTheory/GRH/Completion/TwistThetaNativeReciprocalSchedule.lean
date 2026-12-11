import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeRectangleInverse

/-! A computed accuracy schedule for the original rectangular reciprocal product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeReciprocalSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody rawMobiusCharacterBody)
open TwistThetaNativeDirichletProduct (productBudget)
open TwistThetaNativeRectangleInverse (native_rectangle_inverse)
open TwistThetaRightDirichletPrefix (dirichletPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tailScale (P : PTm n) : PTm n := num 96*P

def convolutionError (X : PTm n) : PTm n := X*(succ X*productBudget+succ X*productBudget)

/-- The clock funds both the finite reciprocal-square caps and the full
accumulated divisor multiplication error. -/
def inverseClock (X P : PTm n) : PTm n :=
  binaryLength (num 14*(X*X)+two*convolutionError X*P)

theorem coefficient_clock_paid (X P r : PTm n) (hlate : Γ ⊢[PRAAx] le (inverseClock X P) r) :
    Γ ⊢[PRAAx] le (num 14*(X*X)) (unit r) := by
  have pay := (binary_length_correct (Γ := Γ) (num 14*(X*X)+two*convolutionError X*P)).andE₁
  exact le_trans (le_add_right _ _) (le_trans pay (GaussianExponentialReference.unit_monotone hlate))

/-- The two actual Dirichlet prefixes have reciprocal product accuracy
`1/P` at a computed clock and at every later square cutoff. -/
theorem native_rectangle_at_scale (q o d c X P r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hPhase : Γ ⊢[PRAAx] le (phaseClock r) c)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hP : Γ ⊢[PRAAx] le one P) (hX : Γ ⊢[PRAAx] le (tailScale P*tailScale P) X)
    (hClock : Γ ⊢[PRAAx] le (inverseClock X P) r) :
    let x := characterData q o c s
    Γ ⊢[PRAAx] distanceBounded
      (qmul (dirichletPrefix rawCharacterBody X d x r w B)
        (dirichletPrefix rawMobiusCharacterBody X d x r w B)) qone one P := by
  intro x
  let Y := tailScale P
  let E := convolutionError X
  let U := unit r
  have hY : Γ ⊢[PRAAx] le one Y := by ipra_pos with [hP] using [Y, tailScale]
  have positiveX : Γ ⊢[PRAAx] le one X := le_trans (positive_product Y Y hY hY) hX
  have hU := unit_positive (Γ := Γ) r
  have late := GaussianExponentialReference.unit_monotone hClock
  have paid := (binary_length_correct (Γ := Γ) (num 14*(X*X)+two*E*P)).andE₁
  have convolution : Γ ⊢[PRAAx] le (two*E*P) U :=
    le_trans (le_add_left _ _) (le_trans paid late)
  have error := native_rectangle_inverse q o d c X Y (succ X) r s w B hq ho hd hodd hPhase hB hw
    positiveX hY hX (le_refl _) (coefficient_clock_paid X P r hClock)
  have radius : Γ ⊢[PRAAx] le ((num 48*U+E*Y)*P) (one*(Y*U)) :=
    le_congr (by dsimp only [Y, tailScale]; ipra_ring) (by dsimp only [Y, tailScale]; ipra_ring)
      (add_le_add₂ (le_refl (num 48*P*U)) (mul_le_mul_left (num 48*P) convolution))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product Y U hY hU) hP radius error

#print axioms native_rectangle_at_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeReciprocalSchedule
