import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterAxis

/-! A nonzero Gaussian margin for four residue columns once the common
smallest mass has been factored through the character's finite cycle. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueAxisMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents radius_numerator_norm)
open GaussianRationalHorner (qadd qmul positive_product qadd_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open PrincipalRawPoleSample (lower_weaken)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalHorner (ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalFiniteSum (add_shuffle)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalLowerBounds (lower_congr)

/-- The four supported unit rows of the literal sampled character cycle. -/
def cycle (z w k : PTm n) := qadd (qadd (qadd qone z) w) k

def weighted (A B C F D z w k : PTm n) :=
  let R (v : PTm n) := radiusPoint v D
  qadd (qadd (qadd (R A) (qmul z (R B))) (qmul w (R C))) (qmul k (R F))

private theorem mul_right (x y f : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd x y) f ≐ qadd (qmul x f) (qmul y f) :=
  (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
    (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

/-- Regroup each column into its excess and its common fourth mass.
This identity uses the literal normalized Gaussian arithmetic. -/
theorem center (A B C F D z w k : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    let R (v : PTm n) := radiusPoint v D
    Γ ⊢[PRAAx] weighted (A+F) (B+F) (C+F) F D z w k ≐
      qadd (R A) (qadd (qadd (qmul z (R B)) (qmul w (R C))) (qmul (cycle z w k) (R F))) := by
  intro R
  let G := R F
  have split (x u : PTm n) : Γ ⊢[PRAAx] qmul u (R (x+F)) ≐ qadd (qmul u (R x)) (qmul u G) :=
    (qmul_congr (.eqRefl _) (radius_add_same x F D hd).eqSymm).eqTrans (qmul_add _ _ _)
  have first := (qadd_congr (radius_add_same A F D hd).eqSymm (split B z)).eqTrans
    (add_shuffle (R A) G (qmul z (R B)) (qmul z G))
  have second := (qadd_congr first (split C w)).eqTrans (add_shuffle _ _ _ _)
  have third := (qadd_congr second (.eqRefl (qmul k G))).eqTrans (qadd_associative _ _ _)
  have oneG : Γ ⊢[PRAAx] qmul qone G ≐ G := (qmul_commutative _ _).eqTrans
    (qmul_one_right G (ofGaussian_canonical _ _ hd))
  have pair := (mul_right (Γ := Γ) qone z G).eqTrans (qadd_congr oneG (.eqRefl _))
  have triple := (mul_right (qadd qone z) w G).eqTrans (qadd_congr pair (.eqRefl _))
  have four := (mul_right (qadd (qadd qone z) w) k G).eqTrans (qadd_congr triple (.eqRefl _))
  exact third.eqTrans ((qadd_congr (qadd_associative _ _ _) four.eqSymm).eqTrans (qadd_associative _ _ _))

/-- The error estimate may have zero numerator. Use a single positive
guard unit in the finer error denominator to invoke the reverse triangle. -/
private theorem positive_reserve (A D U E z : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le one U)
    (hz : Γ ⊢[PRAAx] bounded z E (U*D)) (canonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z)
    (reserve : Γ ⊢[PRAAx] le (U*D+(num 128*E+one)) (num 128*(U*A))) :
    Γ ⊢[PRAAx] lower (qadd (radiusPoint A D) z) one (num 128) := by
  let X := U*D
  let Y := num 128*E+one
  let F := num 128*X
  let r := radiusPoint A D
  let t := qadd r z
  have hx := positive_product U D hu hd
  have h128 := Common.one_le_succ (Γ := Γ) (num 127 : PTm n)
  have hf := positive_product (num 128) X h128 hx
  have raw : Γ ⊢[PRAAx] lower r A D :=
    lower_from_representation _ _ _ _ _ hd hd (radius_represents A D hd)
      (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (radius_numerator_norm A)).eqTrans (by ipra_ring)).eqSymm
        (le_refl (A*A*(D*D))))
  have cover : Γ ⊢[PRAAx] le ((X+Y)*D) (A*F) :=
    le_congr (.eqRefl _) (by dsimp only [F,X]; ipra_ring) (mul_le_mul_right D reserve)
  have ref := lower_weaken r (X+Y) F A D hf hd cover raw
  have delta : Γ ⊢[PRAAx] distanceBounded t r E X := bound_congr
    (qadd_sub_cancel r z canonical).eqSymm (.eqRefl _) (.eqRefl _) hz
  have near := distance_radius_mono r t E X Y F hx hf
    (le_of_eq_add (d := X) (by dsimp only [Y,F]; ipra_ring)) (distance_symmetric _ _ _ _ hx delta)
  have remaining := GaussianRationalLowerWithError.lower_after_error r t X Y F (le_add_left one _) hf ref near
  exact lower_weaken t one (num 128) X F h128 hf (le_of_eq_add (d := zero) (by dsimp only [F]; ipra_ring)) remaining

/-- In units of D, A,B,C are the first three masses after subtracting
the fourth mass F. The generated cycle contributes only F/U. -/
theorem centered_lower (A B C F D U z w cycle : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le one U)
    (gap : Γ ⊢[PRAAx] le (num 64*(B+C)+D) (num 64*A))
    (clock : Γ ⊢[PRAAx] le (num 128*(B+C+F)+one) (U*D))
    (hz : Γ ⊢[PRAAx] bounded z (U+one) U) (hw : Γ ⊢[PRAAx] bounded w (U+one) U)
    (hcycle : Γ ⊢[PRAAx] bounded cycle one U) :
    let R (x : PTm n) := radiusPoint x D
    Γ ⊢[PRAAx] lower (qadd (R A) (qadd (qadd (qmul z (R B)) (qmul w (R C))) (qmul cycle (R F)))) one (num 128) := by
  intro R
  have pos := positive_product U D hu hd
  have x := bounded_product _ _ _ _ _ _ hu hd hz (radius_bounded B D hd)
  have y := bounded_product _ _ _ _ _ _ hu hd hw (radius_bounded C D hd)
  have f := bounded_product _ _ _ _ _ _ hu hd hcycle (radius_bounded F D hd)
  have xy := bounded_sum_same _ _ _ _ _ pos x y
  have all := bounded_sum_same _ _ _ _ _ pos xy f
  apply positive_reserve A D U _ _ hd hu all (qadd_canonical _ _)
  have gain := mul_le_mul_left (two*U) gap
  ipra_le sl gain + sl clock

theorem weighted_lower (A B C F D U z w k : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le one U)
    (gap : Γ ⊢[PRAAx] le (num 64*(B+C)+D) (num 64*A))
    (clock : Γ ⊢[PRAAx] le (num 128*(B+C+F)+one) (U*D))
    (hz : Γ ⊢[PRAAx] bounded z (U+one) U) (hw : Γ ⊢[PRAAx] bounded w (U+one) U)
    (hcycle : Γ ⊢[PRAAx] bounded (cycle z w k) one U) :
    Γ ⊢[PRAAx] lower (weighted (A+F) (B+F) (C+F) F D z w k) one (num 128) :=
  lower_congr (center A B C F D z w k hd).eqSymm (.eqRefl _) (.eqRefl _)
    (centered_lower A B C F D U z w _ hd hu gap clock hz hw hcycle)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueAxisMargin
