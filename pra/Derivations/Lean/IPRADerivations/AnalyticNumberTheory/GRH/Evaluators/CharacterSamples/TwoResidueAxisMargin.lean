import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisMargin
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! A quarter unit of excess mass in the positive residue gives an
eighth-unit lower bound after the second residue is multiplied by its
finite-precision character sample. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwoResidueAxisMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents radius_numerator_norm)
open GaussianRationalHorner (qadd qmul positive_product qmul_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open PrincipalRawPoleSample (lower_weaken)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eighth (A B D M U z : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (gap : Γ ⊢[PRAAx] le (num 4*B+D) (num 4*A))
    (cap : Γ ⊢[PRAAx] le B (M*D)) (clock : Γ ⊢[PRAAx] le (num 8*M+one) U)
    (root : Γ ⊢[PRAAx] bounded z (U+one) U) :
    Γ ⊢[PRAAx] lower (qadd (radiusPoint A D) (qmul z (radiusPoint B D))) one (num 8) := by
  let X := U*D
  let Y := num 8*((U+one)*B)+one
  let E := num 8*X
  let r := radiusPoint A D
  let t := qadd r (qmul z (radiusPoint B D))
  have hu : Γ ⊢[PRAAx] le one U := le_trans (le_add_left one _) clock
  have hx := positive_product U D hu hd
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have he := positive_product (num 8) X h8 hx
  have hy : Γ ⊢[PRAAx] le one Y := le_add_left _ _
  have raw : Γ ⊢[PRAAx] lower r A D :=
    lower_from_representation _ _ _ _ _ hd hd (radius_represents A D hd)
      (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (radius_numerator_norm A)).eqTrans (by ipra_ring)).eqSymm
        (le_refl (A*A*(D*D))))
  have spare : Γ ⊢[PRAAx] le (num 8*B+one) X := by
    have h := mul_le_mul_right D clock
    dsimp only [X]
    ipra_le 8*sl cap + sl hd + sl h
  have budget : Γ ⊢[PRAAx] le (X+Y) (num 8*U*A) := by
    have g := mul_le_mul_left (two*U) gap
    dsimp only [X,Y] at *
    ipra_le sl spare + sl g
  have cover : Γ ⊢[PRAAx] le ((X+Y)*D) (A*E) :=
    le_congr (.eqRefl _) (by dsimp only [E,X]; ipra_ring) (mul_le_mul_right D budget)
  have ref := lower_weaken r (X+Y) E A D he hd cover raw
  have scaled := bounded_product _ _ _ _ _ _ hu hd root (radius_bounded B D hd)
  have increment : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded t r ((U+one)*B) X :=
    bound_congr (qadd_sub_cancel r _ (qmul_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _) scaled
  have err := distance_symmetric _ _ _ _ hx increment
  have room : Γ ⊢[PRAAx] le (((U+one)*B)*E) (Y*X) :=
    le_of_eq_add (d := X) (by dsimp only [Y,E]; ipra_ring)
  have near := distance_radius_mono r t _ X Y E hx he room err
  have l := GaussianRationalLowerWithError.lower_after_error r t X Y E hy he ref near
  exact lower_weaken t one (num 8) X E h8 he (le_of_eq_add (d := zero) (by dsimp only [E]; ipra_ring)) l

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwoResidueAxisMargin
