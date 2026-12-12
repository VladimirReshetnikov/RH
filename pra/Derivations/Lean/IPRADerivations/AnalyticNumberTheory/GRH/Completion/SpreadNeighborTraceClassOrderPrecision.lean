import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderCompare

/-! Pay the finite-product error in binary digits. Scheduling at
the positive successor presentation of the conductor keeps the
same budget for both conjugates and all primitive labels. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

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

open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumQuadraticProductRows (constantRows basisRows negativePrime)
open TerminalVacuumCyclotomicMultiplication (coefficients)
open TerminalVacuumCyclotomicPrimitiveLabels (label unit_label)
open RationalGaussianEmbedding (subst_embed subst_scalarZero subst_scalarOne)

ipra_subst remainder [RationalMonicSplitProduct.subst_productRemainder,
  CyclotomicProgramTable.subst_cyclotomicRow,CyclotomicProgramTable.subst_cyclotomicDegree]
ipra_subst constant [constantRows,TerminalVacuumCyclotomicAffineRows.subst_affineRows,
  subst_remainder,CyclotomicProgramTable.subst_cyclotomicDegree,negativePrime]
ipra_subst linear [basisRows,TerminalVacuumCyclotomicAffineRows.subst_affineRows,
  subst_remainder,CyclotomicProgramTable.subst_cyclotomicDegree,subst_scalarOne]
ipra_subst observation [TerminalVacuumCyclotomicMultiplication.observation,
  TerminalVacuumCyclotomicEvaluation.subst_observed,coefficients,
  CyclotomicProgramTable.subst_cyclotomicDegree,GaussianPolynomialMonicCompanion.subst_values,
  RationalRowSpanGaussianEmbedding.subst_matrix,subst_embed,subst_scalarZero]
ipra_subst value [specialize,GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qmul,
  subst_observation]

def bits (q H L t : PTm n) := t+binaryLength (price (succ (pred q)) H L)
def clock (q G H K L t : PTm n) :=
  phaseFloor (succ (pred q)) G H K L (bits q H L t)

private theorem paid (lower : Bool) (q G H K L p a t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] gcd q a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock q G H K L t) p) :
    let P := succ (pred q)
    let obs := value P p a (sample lower (bits q H L t))
    Γ ⊢[PRAAx] distanceBounded (qmul (obs G H) (obs K L))
      (obs (constant P G H K L) (linear P G H K L)) one (unit t) := by
  intro P _
  have m := Common.pos_of_one_le hq
  have ha' : Γ ⊢[PRAAx] gcd P a ≐ one := by
    ipra_rw [m] at ha using [gcd]
    exact ha
  let C := price P H L
  let s := bits q H L t
  have eq : Γ ⊢[PRAAx] unit (binaryLength C)*unit t ≐ one*unit s :=
    (mul_comm _ _).eqTrans ((pw_add two t _).eqSymm.eqTrans (one_mul _).eqSymm)
  have pay := le_congr (.eqRefl _) eq (mul_le_mul_right (unit t) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) pay
    (compare lower (pred q) G H K L p a s ha' late)

private theorem transport (P G H K L p a w t : PTm n) (e : Γ ⊢[PRAAx] q ≐ P)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul (value P p a w G H) (value P p a w K L))
      (value P p a w (constant P G H K L) (linear P G H K L)) one (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value q p a w G H) (value q p a w K L))
      (value q p a w (constant q G H K L) (linear q G H K L)) one (unit t) := by
  ipra_rw [e] using [subst_constant,subst_linear,subst_value,GaussianRationalHorner.subst_qmul,
    GaussianRationalMetric.subst_distanceBounded]
  exact h

theorem at_label (lower : Bool) (G H K L p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q))
    (late : Γ ⊢[PRAAx] le (clock q G H K L t) p) :
    let obs := value q p (label q r) (sample lower (bits q H L t))
    Γ ⊢[PRAAx] distanceBounded (qmul (obs G H) (obs K L))
      (obs (constant q G H K L) (linear q G H K L)) one (unit t) :=
  transport _ _ _ _ _ _ _ _ _ (Common.pos_of_one_le hq)
    (paid lower q G H K L p _ t hq (unit_label q r hq hr) late)

#print axioms at_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
