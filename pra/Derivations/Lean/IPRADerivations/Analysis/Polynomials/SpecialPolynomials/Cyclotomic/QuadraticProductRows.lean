import IPRADerivations.Analysis.Polynomials.Representation.RationalAffineRows
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegerConvolution
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactDegree
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! # Quadratic products of integral cyclotomic coefficient rows -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticCyclotomicProduct

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow cyclotomic_row_length
  cyclotomic_row_shape cyclotomic_row_integer)
open CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalMonicSplitProduct (productRemainder)
open SpreadNeighborOrderEvaluation (change_count integral_reduction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

def remainder (P G H : PTm n) := productRemainder (cyclotomicRow P) G H (cyclotomicDegree P)

theorem integer_remainder (G H : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (g : Γ ⊢[PRAAx] integerRows G (phi P) zero) (h : Γ ⊢[PRAAx] integerRows H (phi P) zero) :
    Γ ⊢[PRAAx] integerRows (remainder P G H) (cyclotomicDegree P) zero := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi P hP
  exact integral_reduction (cyclotomicRow P) G H (cyclotomicDegree P)
    (le_congr (.eqRefl _) e.eqSymm (AnalyticNumberTheory.Order.phi_positive hP))
    (cyclotomic_row_length _) (cyclotomic_row_shape _) (cyclotomic_row_integer _)
    (change_count e.eqSymm g) (change_count e.eqSymm h)

#print axioms integer_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticCyclotomicProduct

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticProductRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicProgramTable (cyclotomicDegree)
open CyclotomicRowsIntegerScalars (integer_one integer_negative)
open CyclotomicRowsIntegerCompanion (integerRows)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalGaussianEmbedding (scalarOne)
open SpreadNeighborOrderEvaluation (change_count integral_affine)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_shape)
open TerminalVacuumQuadraticCyclotomicProduct (remainder integer_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativePrime (d : PTm n) := RationalArithmetic.negative (GaussianEuclideanDistanceName.fraction d one)

def constantRows (P d G H K L : PTm n) :=
  affineRows (remainder P G K) (remainder P H L) (negativePrime d) (cyclotomicDegree P)

def basisRows (P G H K L : PTm n) :=
  affineRows (remainder P G L) (remainder P H K) scalarOne (cyclotomicDegree P)

theorem product_shape (P d G H K L : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rowShape (constantRows P d G H K L) (phi P) zero ⋏
      rowShape (basisRows P G H K L) (phi P) zero := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi P hP
  exact .andI
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) e (.eqRefl _)
      (affine_shape _ _ _ _))
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) e (.eqRefl _)
      (affine_shape _ _ _ _))

theorem integer_product_rows (P d G H K L : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (g : Γ ⊢[PRAAx] integerRows G (phi P) zero) (h : Γ ⊢[PRAAx] integerRows H (phi P) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi P) zero) (l : Γ ⊢[PRAAx] integerRows L (phi P) zero) :
    Γ ⊢[PRAAx] integerRows (constantRows P d G H K L) (phi P) zero ⋏
      integerRows (basisRows P G H K L) (phi P) zero := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi P hP
  have hd : Γ ⊢[PRAAx] RationalSupMetric.denominatorOf (negativePrime d) ≐ one :=
    integer_negative _ (RationalIntegerNormalization.normalize_unit_denominator _)
  exact .andI
    (change_count e (integral_affine _ _ _ _ (integer_remainder _ _ hP g k)
      (integer_remainder _ _ hP h l) hd))
    (change_count e (integral_affine _ _ scalarOne _ (integer_remainder _ _ hP g l)
      (integer_remainder _ _ hP h k) integer_one))

#print axioms product_shape
#print axioms integer_product_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticProductRows
