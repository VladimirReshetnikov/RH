import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseOrdinateDoubling
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerRetainedFactorRows

/-! The Euler samples at a signed ordinate and at its double satisfy
the same disk and square tests as the real-axis samples. The second
ordinate clock may be fixed independently of the first. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerTwistedSamples

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalPowerAlgebra (qmul_shuffle qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open ChangedLevelCharacterSamples (sample)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareIndex squareSourceDigit square_index_lookup)
open GeneratedCharacterSquareSamples (square_sample_product)
open CharacterCyclicRootMultiplication (cyclicProductBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareBudget (C : PTm n) := num 38+num 4*C

private theorem unit_four (s : PTm n) : Γ ⊢[PRAAx] unit (s+two) ≐ num 4*unit s :=
  ((pw_add two s two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))).eqTrans (mul_comm _ _)

private theorem unit_eight (s : PTm n) : Γ ⊢[PRAAx] unit (s+num 3) ≐ num 8*unit s :=
  ((pw_add two s (num 3)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 3))).eqTrans (mul_comm _ _)

private theorem close_radius {z : PTm n} (H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hz : Γ ⊢[PRAAx] bounded z (H+one) H) : Γ ⊢[PRAAx] bounded z two one :=
  bounded_radius_mono _ _ _ _ _ hH (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left H hH)) hz

private theorem combine_radii (x v H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hx : Γ ⊢[PRAAx] bounded x (num 4*H+one) (num 4*H))
    (hv : Γ ⊢[PRAAx] bounded v (num 4*H+one) (num 4*H)) :
    Γ ⊢[PRAAx] bounded (qmul x v) (H+one) H := by
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hH
  have sq : Γ ⊢[PRAAx] le H (H*H) := le_congr (Common.mul_one_right H) (.eqRefl _) (mul_le_mul_left H hH)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h4 h4) hH
    (by ipra_le sl sq + 7*sl (zero_le (H*H))) (bounded_product _ _ _ _ _ _ h4 h4 hx hv)

private theorem phase_radius (s p N u v D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.sample p N u v D) (num 4*unit s+one) (num 4*unit s) := by
  have grown := le_congr (unit_eight s) (.eqRefl _) (unit_monotone hp)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive p) (positive_product _ _ (Common.one_le_succ (num 3)) (unit_positive s))
    (by ipra_le sl grown) (ComplexPhaseMagnitude.sample_bound p N u v D (.andI hN hD))

/-- Combine a character-square test with the actual doubled-ordinate
phase law. This is common to a retained square character and the
principal square of a real character. -/
theorem twisted (s p p₂ N u v D x y C : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (s+num 3) p₂)
    (hx : Γ ⊢[PRAAx] bounded x (unit (s+two)+one) (unit (s+two)))
    (hy : Γ ⊢[PRAAx] bounded y (unit (s+two)+one) (unit (s+two)))
    (hxy : Γ ⊢[PRAAx] distanceBounded (qmul x x) y C (unit s)) :
    let z := qmul x (ComplexPhase.sample p N u v D)
    let w := qmul y (ComplexPhase.sample p₂ N (two*u) (two*v) D)
    Γ ⊢[PRAAx] bounded z (unit s+one) (unit s) ⋏
      (bounded w two one ⋏ distanceBounded w (qmul z z) (squareBudget C) (unit s)) := by
  intro z w
  let H := unit s
  let a := ComplexPhase.sample p N u v D
  let b := ComplexPhase.sample p₂ N (two*u) (two*v) D
  have hH := unit_positive (Γ := Γ) s
  have four := unit_four (Γ := Γ) s
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hH
  have ax := bound_congr (.eqRefl _) (congrAdd four (.eqRefl one)) four hx
  have ay := bound_congr (.eqRefl _) (congrAdd four (.eqRefl one)) four hy
  have ra := phase_radius s p N u v D hN hD hp
  have rb := phase_radius s p₂ N (two*u) (two*v) D hN hD hp₂
  have rz := combine_radii x a H hH ax ra
  have rw := close_radius H hH (combine_radii y b H hH ay rb)
  have by' := close_radius (num 4*H) h4 ay
  have ba := close_radius (num 4*H) h4 ra
  have aa := bound_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two*two ≐ num 4) (.eqRefl _) (bounded_product_one ba ba)
  have phase := ComplexPhaseOrdinateDoubling.sample_double_at s p p₂ N u v D hN hD
    (le_trans (le_add_right _ _) hp) (le_trans (le_add_right _ _) hp₂)
  have step := distance_mul_left_one hH by' (distance_symmetric _ _ _ _ hH phase)
  have step' := distance_mul_left_one hH aa (distance_symmetric _ _ _ _ hH hxy)
  have right := (qmul_commutative (Γ := Γ) (qmul a a) (qmul x x)).eqTrans (qmul_shuffle x x a a)
  have step₂ := distance_congr (qmul_commutative (qmul a a) y) right (.eqRefl _) (.eqRefl _) step'
  exact .andI rz (.andI rw (distance_congr (.eqRefl _) (.eqRefl _) (by unfold squareBudget; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hH step step₂)))

/-- Both factors are the original stored characters in the nonreal branch. -/
theorem retained (s q o j c p p₂ N u v D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hj : Γ ⊢[PRAAx] lt j q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o j))
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phaseClock (s+two)) c)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (s+num 3) p₂) :
    let z := qmul (sample q o c N) (ComplexPhase.sample p N u v D)
    let w := qmul (sample q (squareIndex q o) c N) (ComplexPhase.sample p₂ N (two*u) (two*v) D)
    Γ ⊢[PRAAx] bounded z (unit s+one) (unit s) ⋏
      (bounded w two one ⋏ distanceBounded w (qmul z z) (squareBudget cyclicProductBudget) (unit s)) := by
  have h : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c := le_trans
    (add_le_add_right (num 526) (le_trans (le_trans (le_add_right _ _) (le_add_right (s+two) (s+two)))
      (le_add_right _ _))) hc
  exact twisted s p p₂ N u v D _ _ _ hN hD hp hp₂
    (sample_bound q o c N (s+two) hq ho hc)
    (sample_bound q (squareIndex q o) c N (s+two) hq (square_index_lookup q o j hq ho hj hw).andE₁ hc)
    (square_sample_product q o j c N s hq ho hj hw h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerTwistedSamples
