import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductResidual
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientAction
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalReducedComposition

/-! # Evaluating a computed product in a monic quotient

Store the product in descending order with the same width as the
two input coefficient lists. The required root precision depends on
the quotient and the radius, so one choice works at every root. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicProductList

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalConstantEvaluation (value)
open RationalMonicEulerQuotient (original)
open RationalMonicProductResidual (product_bound productCost subst_productCost normalized_original)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialBuffersGaussianEmbedding (normalized subst_normalized)
open RationalPolynomialGaussianEmbedding (coefficients)
open RationalReducedComposition (strip_coeffs)
open RationalScalarRows (rows shaped read_rows subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productList (F J K m : PTm n) :=
  RationalMonicAction.productList (rows (normalized F m) m) (rows J m) (rows K m) m

def productDemand (F J K m R D : PTm n) :=
  D * (productCost (rows (normalized F m) m) (rows J m) (rows K m) m R + one)

ipra_subst productList [RationalMonicAction.subst_productList,subst_rows,subst_normalized]
ipra_subst productDemand [subst_productCost,subst_rows,subst_normalized]

theorem product_length (F J K m : PTm n) : Γ ⊢[PRAAx] length (productList F J K m) ≐ m :=
  sequence_length _ _ _

theorem product_coefficients (F J K m : PTm n) :
    Γ ⊢[PRAAx] coefficients (productList F J K m) m ≐
      scalarRows (productRemainder (rows (normalized F m) m) (rows J m) (rows K m) m) m :=
  strip_coeffs _ _

theorem productDemand_positive (F J K m R D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (productDemand F J K m R D) :=
  Common.one_le_mul _ _ hd (le_add_left _ _)

theorem product_precision (F J K m R z D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one (productDemand F J K m R D)) :
    Γ ⊢[PRAAx] distanceBounded (value (productList F J K m) m z)
      (qmul (value J m z) (value K m z)) one D := by
  have h := productDemand_positive F J K m R D hd
  have r := bound_congr (evaluate_congr (normalized_original F m).eqSymm (.eqRefl z))
    (.eqRefl _) (.eqRefl _) root
  have b := product_bound _ (rows J m) (rows K m) _ _ _ _ _ hm h
    (sequence_length _ _ _) (shaped _ _) hz r
  refine distance_congr (evaluate_congr (product_coefficients F J K m).eqSymm (.eqRefl z))
    (qmul_congr (evaluate_congr (read_rows J m).eqSymm (.eqRefl z))
      (evaluate_congr (read_rows K m).eqSymm (.eqRefl z))) (.eqRefl _) (.eqRefl _) ?_
  refine distance_symmetric _ _ _ _ hd (distance_radius_mono _ _ _ _ _ _ h hd ?_ b)
  unfold productDemand
  ipra_rw [one_mul,one_mul,mul_comm (productCost _ _ _ _ _) D]
  exact mul_le_mul_left _ (le_add_right _ _)

#print axioms subst_productList
#print axioms subst_productDemand
#print axioms product_length
#print axioms product_coefficients
#print axioms productDemand_positive
#print axioms product_precision

end LeanProofs.IPRA.Analysis.RationalMonicProductList
