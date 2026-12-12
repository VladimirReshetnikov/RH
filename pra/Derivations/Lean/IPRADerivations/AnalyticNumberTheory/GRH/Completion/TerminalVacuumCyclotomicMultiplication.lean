import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsProductDecomposition

/-! The computed monic product remainder has the same value as the
product of the original power-basis observations, with separate costs
for the phase comparison and the monic residual. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicMultiplication

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPolynomialMonicCompanion (rowShape values monicValues values_length)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (evaluate qmul qadd horner_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianUniformFiniteSumBound (summandsBounded)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicSplitProduct (productRemainder)
open TerminalVacuumCyclotomicPowers (generator clock)
open TerminalVacuumCyclotomicEvaluation (observed evaluate_distance coeffBody)
open CyclotomicRowsProductDecomposition (productQuotient product_remainder_decomposition)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "embeddedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero

def coefficients (G m : PTm n) := values (embeddedRows G m one) m atZero

def value (G m p P a : PTm n) := evaluate (coefficients G m) (generator p P a)

def rootResidual (F m p P a : PTm n) := evaluate (monicValues (embeddedRows F m one) m atZero) (generator p P a)

def quotientValue (F G H m p P a : PTm n) := evaluate (productQuotient F G H m) (generator p P a)

def observation (G m p P a : PTm n) := observed (coefficients G m) (pred m) p P a

/-- The exact division identity identifies the multiplication error
at the actual generator as the product of the monic residual and the
computed quotient. -/
theorem remainder_distance (F G H m p P a E B Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hB : Γ ⊢[PRAAx] le one B) (root : Γ ⊢[PRAAx] bounded (rootResidual F m p P a) E B)
    (quot : Γ ⊢[PRAAx] bounded (quotientValue F G H m p P a) Q one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value G m p P a) (value H m p P a))
      (value (productRemainder F G H m) m p P a) (E*Q) B := by
  let y := generator p P a
  let S := value (productRemainder F G H m) m p P a
  let T := qmul (rootResidual F m p P a) (quotientValue F G H m p P a)
  have read : Γ ⊢[PRAAx] qmul (value G m p P a) (value H m p P a) ≐ qadd T S :=
    product_remainder_decomposition F G H m y hm hF shape
  have cancel := (qsub_congr (read.eqTrans (GaussianReciprocalHorner.qadd_commutative T S)) (.eqRefl S)).eqTrans
    (qadd_sub_cancel S T (GaussianRationalHorner.qmul_canonical _ _))
  exact bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one_right hB root quot)

/-- Comparison in the original phase-sum chart. All three coefficient
lists are the stored rows of the same product-remainder program. -/
theorem observed_product (F G H m p P a t A E Q U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (clock (pred m) t) p)
    (root : Γ ⊢[PRAAx] bounded (rootResidual F m p P a) E (unit t))
    (quot : Γ ⊢[PRAAx] bounded (quotientValue F G H m p P a) Q one)
    (hU : Γ ⊢[PRAAx] bounded (value G m p P a) U one)
    (hV : Γ ⊢[PRAAx] bounded (observation H m p P a) V one)
    (cg : Γ ⊢[PRAAx] summandsBounded coeffBody (succ (pred m)) (pairT (coefficients G m) (pred m)) A one)
    (ch : Γ ⊢[PRAAx] summandsBounded coeffBody (succ (pred m)) (pairT (coefficients H m) (pred m)) A one)
    (cr : Γ ⊢[PRAAx] summandsBounded coeffBody (succ (pred m))
      (pairT (coefficients (productRemainder F G H m) m) (pred m)) A one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (observation G m p P a) (observation H m p P a))
      (observation (productRemainder F G H m) m p P a)
      ((V*(succ (pred m)*A)+U*(succ (pred m)*A))+E*Q+succ (pred m)*A) (unit t) := by
  let R := productRemainder F G H m
  let w := unit t
  have hw := unit_positive (Γ := Γ) t
  have approx (D : PTm n) (caps : Γ ⊢[PRAAx]
      summandsBounded coeffBody (succ (pred m)) (pairT (coefficients D m) (pred m)) A one) :
      Γ ⊢[PRAAx] distanceBounded (value D m p P a) (observation D m p P a) (succ (pred m)*A) w :=
    evaluate_distance (coefficients D m) (pred m) p P a A t
      ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm)) hP hp caps
  have rev := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hw (approx G cg)
  have left := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hw hV rev)
  have right := distance_mul_left_one hw hU (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hw (approx H ch))
  have product := distance_triangle_same _ _ _ _ _ _ hw left right
  have middle := remainder_distance F G H m p P a E w Q hm hF shape hw root quot
  exact distance_triangle_same _ _ _ _ _ _ hw (distance_triangle_same _ _ _ _ _ _ hw product middle) (approx R cr)

#print axioms remainder_distance
#print axioms observed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicMultiplication
