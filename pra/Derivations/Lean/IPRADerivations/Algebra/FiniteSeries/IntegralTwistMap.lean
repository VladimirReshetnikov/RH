import IPRADerivations.Algebra.FiniteSeries.IntegralTwist
import IPRADerivations.Algebra.FiniteSeries.MapIndexDivisibility
import IPRADerivations.Algebra.FiniteSeries.SeedProjection
import IPRADerivations.Algebra.FiniteSeries.PowerSeparator
import IPRADerivations.Algebra.FiniteSeries.JetMapRescale
import IPRADerivations.Algebra.FiniteSeries.PowerComposition
import IPRADerivations.Algebra.FiniteSeries.CoordinateScalarMap
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # The integral twist under a coefficient homomorphism

An integral twist of a series `Y` at a point `z` consists of a separation
statement for the powers of `z` and of a divisibility statement for the twist
quotient of `Y`. Both are natural under a coefficient homomorphism of the same
modulus:

* `separation_error_map`, `primitive_residue_map`: the separation equation is
  an equation in the algebra, so its witnesses map to witnesses;
* `twist_quotient_map`: the twist quotient is built from products, powers and
  a rescaling;
* `integral_twist_map`: hence the integral twist of `Y` at `z` gives the
  integral twist of the image of `Y` at the image of `z`.

`coeff_map_scalar` records that such a homomorphism fixes scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients] {n : ℕ}
  {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism fixes scalars. -/
theorem coeff_map_scalar (φ : PTm 2) (q D R₁ S₁ q' F R S x c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q D))
    (hq' : Γ ⊢[PRAAx] le two q') (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q' F))
    (hom : Γ ⊢[PRAAx] coeffHom φ q D R₁ S₁ q' F R S x) :
    Γ ⊢[PRAAx] inst2 φ (coeffScalar q D R₁ S₁ c) x ≐ coeffScalar q' F R S c := by
  unfold coeffScalar
  exact (coeff_map_scale_of_hom φ q D R₁ S₁ q' F R S x c _ hq hD hR₁ hq' hF hR hom).eqTrans
    (scalar_right_congr _ _ _ hom.andE₂.andE₁)

/-- The separation equation passes to the image, with the images of its witnesses. -/
theorem separation_equation_map (φ : PTm 2) (p k D R₁ S₁ F R S x A W V : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw (pw p k) D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R₁ S₁ (pw p k) F R S x)
    (eq : Γ ⊢[PRAAx] separationEquation p k D R₁ S₁ A W V) :
    Γ ⊢[PRAAx] separationEquation p k F R S (inst2 φ A x) (inst2 φ W x) (inst2 φ V x) := by
  unfold separationEquation at eq ⊢
  dsimp only at eq ⊢
  exact (congrInst2 φ eq (.eqRefl _)).eqTrans
    ((coeff_map_add φ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (sum_congr _ _
        ((coeff_map_add φ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
          (sum_congr _ _ hom.andE₂.andE₁
            (coeff_map_scale_of_hom φ _ _ _ _ _ _ _ _ _ _ _ hq hD hR₁ hq hF hR hom)))
        (coeff_map_mul φ _ _ _ _ _ _ _ _ _ _ _ hom)))

/-- A separation statement passes to the image. -/
theorem separation_error_map (φ : PTm 2) (p k D R₁ S₁ F R S x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw (pw p k) D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R₁ S₁ (pw p k) F R S x)
    (sep : Γ ⊢[PRAAx] separationError p k D R₁ S₁ A) :
    Γ ⊢[PRAAx] separationError p k F R S (inst2 φ A x) := by
  unfold separationError at sep
  ipra_obtain row := sep with [hq,hD,hR₁,hF,hR,hom] using
    [subst_separationError,subst_coeffHom,subst_inst2,pw]
  ipra_obtain eq := row with [hq,hD,hR₁,hF,hR,hom] using
    [subst_separationError,subst_coeffHom,subst_inst2,pw]
  exact separation_error_intro _ _ _ _ _ _ _ _
    (separation_equation_map φ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR₁ hF hR hom eq)

/-- A primitive residue maps to a primitive residue. -/
theorem primitive_residue_map (φ : PTm 2) (p k D R₁ S₁ F R S x Z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw (pw p k) D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R₁ S₁ (pw p k) F R S x)
    (prim : Γ ⊢[PRAAx] primitiveResidue p k D R₁ S₁ Z m) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S (inst2 φ Z x) m := by
  unfold primitiveResidue at prim ⊢
  ipra_enter [hi,hn] with [hq,hD,hR₁,hF,hR,hom] using [subst_separationError,subst_coeffPower,
    subst_coeffHom,subst_inst2,pw]
  ipra_scope i sh Δ shifting [p,k,D,R₁,S₁,F,R,S,x,Z,m]
  have s := (prim.allOpen.wk2.impE hi).impE hn
  have img := separation_error_map φ p' k' D' R₁' S₁' F' R' S' x'
    (coeffPower (pw p' k') D' R₁' S₁' Z' i) hq hD hR₁ hF hR hom s
  ipra_rw [(coeff_map_power φ (pw p' k') D' R₁' S₁' (pw p' k') F' R' S' x' Z' i hom).eqSymm]
    using [subst_separationError]
  exact img

omit [ModularCoefficients] [UnitalCoefficients] in
/-- The twist quotient under a coefficient homomorphism. -/
theorem twist_quotient_map (φ : PTm 2) (p k D R₁ S₁ F R S x d z g Y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R₁ S₁ (pw p k) F R S x) :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (twistQuotient p k D R₁ S₁ d z g Y) ≐
      twistQuotient p k F R S d (inst2 φ z x) g (jetMap φ (succ d) x Y) := by
  unfold twistQuotient jetQuotient jetTwist
  dsimp only
  refine (jet_map_mul φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _))
  refine (jet_map_power φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_power_congr _ _ _ _ _ ?_ (.eqRefl _))
  refine (jet_map_power φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_power_congr _ _ _ _ _ ?_ (.eqRefl _))
  exact jet_map_rescale φ _ _ _ _ _ _ _ _ _ _ _ _ hom

variable [CoordinateCoefficients]

/-- The integral twist under a coefficient homomorphism of the same modulus. -/
theorem integral_twist_map (φ : PTm 2) (p k D R₁ S₁ F R S x d e z g Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw (pw p k) D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R₁ S₁ (pw p k) F R S x)
    (test : Γ ⊢[PRAAx] integralTwist p k D R₁ S₁ d e z g Y) :
    Γ ⊢[PRAAx] integralTwist p k F R S d e (inst2 φ z x) g (jetMap φ (succ d) x Y) := by
  have posq := le_trans Common.one_le_two hq
  unfold integralTwist at test ⊢
  refine .andI (primitive_residue_map φ p k D R₁ S₁ F R S x z _ hq hD hR₁ hF hR hom test.andE₁) ?_
  exact index_divisible_map φ p k D F x d _ _ hp hk
    (hom_nat_scale_of_coeff_hom φ _ D R₁ S₁ _ F R S x posq posq hom)
    (twist_quotient_normalized p k D R₁ S₁ d z g Y posq)
    (twist_quotient_map φ p k D R₁ S₁ F R S x d z g Y hom) test.andE₂

omit [ModularCoefficients] [UnitalCoefficients] [CoordinateCoefficients] in
/-- An integral twist depends on the point and on the series only up to equality. -/
theorem integral_twist_congr (p k F R S d e g : PTm n) {z z' Y Y' : PTm n}
    (hz : Γ ⊢[PRAAx] z ≐ z') (hY : Γ ⊢[PRAAx] Y ≐ Y')
    (h : Γ ⊢[PRAAx] integralTwist p k F R S d e z g Y) :
    Γ ⊢[PRAAx] integralTwist p k F R S d e z' g Y' := by
  ipra_rw [hz.eqSymm,hY.eqSymm] using [subst_integralTwist]
  exact h

#print axioms coeff_map_scalar
#print axioms separation_equation_map
#print axioms separation_error_map
#print axioms primitive_residue_map
#print axioms twist_quotient_map
#print axioms integral_twist_map
#print axioms integral_twist_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
