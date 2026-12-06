import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingNormResidual
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingProductCaps
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeSeparationReciprocal

/-! # Original rational norm bounds from sampled embedding lists -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingStageCap

open_ipra
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianPolynomialMonicNorm (input)
open GaussianPolynomialMultiplicationResidualBound (leadingRows)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSlackRemoval (slack)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open GaussianScalarListedDiagonal (listBody)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingNormResidual (norm_against_sampled_embedding_product)
open RationalMonicEmbeddingProductCaps (all_product_caps)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicScalarNorm (norm)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

def correctionList (F G m : PTm n) : PTm n :=
  leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m

def sampleError (F G m R A U J : PTm n) : PTm n :=
  let P := A*size (correctionList F G m) R m
  (sensitivity m (U*pw R m+P)*P)*pw (pw J m) m

/-- One paid separated root list and the cap of its original scalar
values give a dyadic norm comparison at the specified clock. -/
theorem norm_slack_of_embedding_stage (F G m L R A B U V J E t : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hJ : Γ ⊢[PRAAx] le one J)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B) (pairwise : Γ ⊢[PRAAx] separation L J)
    (hValues : Γ ⊢[PRAAx] factorsBounded listBody m (sampledValues G m L) U V)
    (pay : Γ ⊢[PRAAx] le (sampleError F G m R A U J*unit t) (E*(B*denominator (correctionList F G m)))) :
    Γ ⊢[PRAAx] slack (embed (norm F G m)) (pw U m) (pw V m) E t := by
  let C := correctionList F G m
  let P := A*size C R m
  let M := U*pw R m+P
  let D := B*denominator C
  let Vc := pw V m
  let Uc := pw U m
  let H := unit t
  let Rho := sampleError F G m R A U J
  let X := embed (norm F G m)
  let Y := GaussianRationalFiniteProduct.qprod listBody m (sampledValues G m L)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (denominator_positive C)
  have hVc : Γ ⊢[PRAAx] le one Vc := pw_one_le hV m
  have common := positive_product _ _ hVc (unit_positive t)
  have payment : Γ ⊢[PRAAx] le (Rho*H) (E*D) := pay
  have paid : Γ ⊢[PRAAx] le (Rho*(Vc*H)) ((E*Vc)*D) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left Vc payment)
  have caps := all_product_caps F G m L R A B U V h hs hR hB hV rows hValues
  have reciprocal := reciprocal_of_separated_roots L m J hs hJ pairwise
  have near := norm_against_sampled_embedding_product F G m L R A B M (pw (pw J m) m)
    h hs hR hB rows reciprocal caps.andE₁ caps.andE₂
  have fitted := distance_radius_mono X Y Rho D (E*Vc) (Vc*H) hD common paid near
  have value := uniform_product_bound listBody m (sampledValues G m L) U V hV hValues
  have cap := bounded_radius_mono Y Uc Vc (Uc*H) (Vc*H) hVc common
    (le_of_eq_add (d := zero) (by ipra_ring)) value
  change Γ ⊢[PRAAx] bounded X (Uc*H+E*Vc) (Vc*H)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (add_comm (E*Vc) (Uc*H)) (.eqRefl _)
    (norm_from_distance_same common fitted cap)

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingStageCap
