import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEulerQuotient
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnSquare
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalDeterminantRemainder
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRowReading
import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantEvaluation

/-! # Products in a monic quotient at approximate roots

The error is the monic residual times the computed quotient. A Horner
bound on that quotient fixes the required precision before choosing
the root approximation. Apply this to a square root of minus one. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicProductResidual

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_monicValues)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalMonicReduction (constant_evaluation evaluate_congr)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalVariableHornerBudget (size subst_size)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianTranslatedNonconstant (recode_eq)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (negative)
open RationalConstantEvaluation (value)
open RationalDivision (rationalEq_recode)
open RationalGaussianEmbedding (scalarOne embed_canonical embed_negative embed_one negative_congr)
open RationalMatrixAlgebra (matEq matEqRow matrix_eq_iff rationalEq_of_lookups)
open RationalMonicConstant (constant)
open RationalMonicEulerQuotient (original productQuotient subst_productQuotient quotient)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalPolynomialBuffersGaussianEmbedding (normalized normalized_at subst_normalized)
open RationalScalarRows (rows shaped cell_at subst_rows read_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_original (F m : PTm n) :
    Γ ⊢[PRAAx] original (normalized F m) m ≐ original F m := by
  have eq : Γ ⊢[PRAAx] coefficientRows (rows (normalized F m) m) m ≐ coefficientRows (rows F m) m := by
    refine (matrix_eq_iff _ _ _ _).iffMpr ?_
    unfold matEq matEqRow
    ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_rows,subst_normalized]
    ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
    exact rationalEq_of_lookups ((cell_at _ _ _ hi).eqTrans (normalized_at _ _ _ hi))
      (cell_at _ _ _ hi) (rationalEq_recode _)
  unfold original polynomial
  ipra_rw [eq] using [subst_monicValues]

def productCost (F G H m R : PTm n) :=
  let Q := productQuotient F G H m
  size Q R (length Q)

ipra_subst productCost [subst_size,subst_length,subst_productQuotient]

theorem product_bound (F G H m R z A D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (polynomial F m) z) A D) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (evaluate (scalarRows G m) z) (evaluate (scalarRows H m) z))
      (evaluate (scalarRows (productRemainder F G H m) m) z) (A*productCost F G H m R) D := by
  have eq := (quotient F G H m z hm len hf).eqTrans (qadd_commutative _ _)
  have err := (qsub_congr eq (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))
  exact bound_congr err.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_right hd root (RationalDeterminantRemainder.horner _ _ z hz))

def imaginaryUnit (F J m : PTm n) :=
  matEq
    (productRemainder (rows (normalized F m) m) (rows J m) (rows J m) m)
    (constant (negative scalarOne) m) m one

ipra_subst imaginaryUnit [RationalMatrixAlgebra.subst_matEq,RationalMonicSplitProduct.subst_productRemainder,
  subst_rows,subst_normalized,RationalMonicConstant.subst_constant,RationalArithmetic.subst_negative,
  RationalGaussianEmbedding.subst_scalarOne]

def cost (F J m R : PTm n) :=
  productCost (rows (normalized F m) m) (rows J m) (rows J m) m R

def demand (F J m R D : PTm n) := D * (cost F J m R + one)

ipra_subst cost [subst_productCost,subst_rows,subst_normalized]
ipra_subst demand [subst_cost]

theorem imaginary_bound (F J m R z A D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (square : Γ ⊢[PRAAx] imaginaryUnit F J m)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) A D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value J m z) (value J m z)) (qnegative qone)
      (A*cost F J m R) D := by
  have read := evaluate_congr (read_rows (Γ := Γ) J m).eqSymm (.eqRefl z)
  have e := (evaluate_congr (RationalPowerColumn.negative_rows hm square) (.eqRefl z)).eqTrans
    ((constant_evaluation _ _ _).eqTrans ((recode_eq _ (embed_canonical _)).eqTrans
      ((embed_negative _).eqTrans (negative_congr embed_one))))
  have h := bound_congr (evaluate_congr (normalized_original F m).eqSymm (.eqRefl z))
    (.eqRefl _) (.eqRefl _) root
  exact distance_congr (qmul_congr read read) e (.eqRefl _) (.eqRefl _)
    (product_bound _ _ _ _ _ _ _ _ hm hd (sequence_length _ _ _) (shaped _ _) hz h)

theorem demand_positive (F J m R D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (demand F J m R D) :=
  Common.one_le_mul _ _ hd (le_add_left _ _)

theorem imaginary_precision (F J m R z D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (square : Γ ⊢[PRAAx] imaginaryUnit F J m)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one (demand F J m R D)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value J m z) (value J m z)) (qnegative qone) one D := by
  have h := demand_positive F J m R D hd
  refine distance_radius_mono _ _ _ _ _ _ h hd ?_ (imaginary_bound F J m R z one _ hm h square hz root)
  unfold demand
  ipra_rw [one_mul,one_mul,mul_comm (cost F J m R) D]
  exact mul_le_mul_left _ (le_add_right _ _)

#print axioms normalized_original
#print axioms subst_productCost
#print axioms product_bound
#print axioms subst_imaginaryUnit
#print axioms subst_cost
#print axioms subst_demand
#print axioms imaginary_bound
#print axioms demand_positive
#print axioms imaginary_precision

end LeanProofs.IPRA.Analysis.RationalMonicProductResidual
