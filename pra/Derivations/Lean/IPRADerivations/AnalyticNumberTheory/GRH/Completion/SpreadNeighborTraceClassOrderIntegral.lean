import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderRows

/-! Closure of the actual quadratic product on integer rows.
No supplied integrality test for a product or a quotient is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborCyclotomic (upperRoot binaryMesh binaryRoot omega mesh_positive order_samples)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumQuadraticSpecialization (specialize normFactor)
open TerminalVacuumQuadraticCyclotomicProduct (observation remainder operandCap)
open TerminalVacuumCyclotomicComputedProduct (paidClock)
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow)
open GaussianPolynomialMonicCompanion (rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a p r t : PTm n}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalSupMetric (denominatorOf)
open CyclotomicRowsIntegerScalars (integerEntries integer_entry_at entries_congr denominator_congr
  integer_add integer_multiply integer_negative integer_zero integer_one product_integer)
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at zeros_integer)

open CyclotomicRowsProductDecomposition (productRows product_shape product_rows_length)
open CyclotomicProgramTable (cyclotomic_row_length cyclotomic_row_shape cyclotomic_row_integer)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_entry)
open TerminalVacuumQuadraticProductRows (negativePrime)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicSplitProduct (productRemainder)
open RationalSupMetric (subst_denominatorOf)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

theorem change_count {F m m' : PTm n} (e : Γ ⊢[PRAAx] m ≐ m')
    (h : Γ ⊢[PRAAx] integerRows F m zero) :
    Γ ⊢[PRAAx] integerRows F m' zero := by
  ipra_rw [← e] using [CyclotomicRowsIntegerCompanion.subst_integerRows]
  exact h

theorem integral_reduction (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (sh : Γ ⊢[PRAAx] rowShape F m zero)
    (f : Γ ⊢[PRAAx] integerRows F m zero)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] integerRows (productRemainder F G H m) m zero := by
  have e := Common.pos_of_one_le hm
  have rows := integer_convolution G H _ _ zero zero (change_count e g) (change_count e h)
  exact CyclotomicRowsRemainderInteger.remainder_integer F (productRows G H m) m (pred m+pred m)
    (.andI hm (.andI len (.andI sh (.andI (product_rows_length _ _ _) (product_shape _ _ _)))))
    f (CyclotomicRowsIntegerCompanion.rows_congr (.eqRefl _) (add_zero zero) rows)

theorem integral_affine (G H A m : PTm n)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (a : Γ ⊢[PRAAx] denominatorOf A ≐ one) :
    Γ ⊢[PRAAx] integerRows (affineRows G H A m) m zero := by
  unfold integerRows integerEntries
  ipra_enter [hi,hj] with [g,h,a]
  have z := le_antisymm (Order.le_of_lt_succ hj) (zero_le _)
  ipra_rw [z] using [subst_entry,subst_denominatorOf]
  exact (denominator_congr (affine_entry _ _ _ _ _ hi)).eqTrans
    (integer_add _ _ (integer_entry_at _ _ _ (integer_row_at _ _ _ _ g hi) (le_refl _))
      (integer_multiply _ _ a (integer_entry_at _ _ _ (integer_row_at _ _ _ _ h hi) (le_refl _))))

theorem integral_product (G H K L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G (phi q) zero) (h : Γ ⊢[PRAAx] integerRows H (phi q) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi q) zero) (l : Γ ⊢[PRAAx] integerRows L (phi q) zero) :
    Γ ⊢[PRAAx] integerRows (constant q G H K L) (phi q) zero ⋏
      integerRows (linear q G H K L) (phi q) zero := by
  let m := cyclotomicDegree q
  have e := CyclotomicExactDegree.cyclotomic_degree_phi q hq
  have red (U V : PTm n) (u : Γ ⊢[PRAAx] integerRows U (phi q) zero)
      (v : Γ ⊢[PRAAx] integerRows V (phi q) zero) :
      Γ ⊢[PRAAx] integerRows (remainder q U V) m zero :=
    integral_reduction (cyclotomicRow q) U V m (CyclotomicCompositeValues.phi_degree_positive q hq)
      (cyclotomic_row_length _) (cyclotomic_row_shape _) (cyclotomic_row_integer _)
      (change_count e.eqSymm u) (change_count e.eqSymm v)
  have d : Γ ⊢[PRAAx] denominatorOf (negativePrime (num 2310)) ≐ one :=
    integer_negative _ (RationalIntegerNormalization.normalize_unit_denominator _)
  have mixed := integral_affine _ _ scalarOne _ (red _ _ g l) (red _ _ h k) integer_one
  have last := red H L h l
  exact .andI (change_count e (integral_affine _ _ _ _ (red _ _ g k) last d))
    (change_count e (integral_affine _ _ scalarOne _ mixed last integer_one))

#print axioms integral_reduction
#print axioms integral_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
