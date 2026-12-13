import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionUnit

/-! Quantitative evaluation of the reduced monomials at the actual primitive
samples. The error numerator uses only the companion orbit and the radius cap. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate)
open GaussianPolynomialMonicCompanion (rowShape values values_length monicValues)
open GaussianMonicCyclicBasis (orbit subst_orbit orbit_basis orbit_zero orbit_succ basis)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_pred)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianBalancedRadiusSyntax (coefficient)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicRow)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianMonicCyclicBasis (unitRows unit_shape subst_unitRows)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation subst_constant
  singleton_lookup singleton_length)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPolynomialBuffers (pad_leading pad_tail)
open GaussianPolynomialMonicCompanion (subst_values)
open GaussianRationalHorner (hornerF subst_evaluate)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same
  distance_symmetric)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (power bound_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianPolynomialMultiplicationResidualBound (leadingRows approximate_stage_evaluation)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open TerminalVacuumCyclotomicPowers (generator cap)
open TerminalVacuumCyclotomicResidualClock (clock)

def leading (q j : PTm n) := leadingRows
  (GaussianPolynomialMultiplicationMatrix.data (modulus q) (unitRows (phi q)) (phi q) zero zero)
  (embed scalarZero) j

def loss (q j : PTm n) := GaussianRationalVariableHornerBudget.size (leading q j) cap j

ipra_subst leading [GaussianPolynomialMultiplicationMatrix.subst_data,subst_modulus,
  GaussianPolynomialMultiplicationResidualBound.subst_leadingRows,subst_unitRows,phi,subst_embed,subst_scalarZero]
ipra_subst loss [GaussianRationalVariableHornerBudget.subst_size,subst_leading,cap,pw,PTm.subst_num]

private theorem residual (k p a t : PTm n) (cop : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    Γ ⊢[PRAAx] bounded (evaluate (monicValues (modulus P) (phi P) (embed scalarZero))
      (generator p P a)) one (unit t) := by
  intro P
  have raw := TerminalVacuumCyclotomicNativeResidual.residual k p a t cop late
    (TerminalVacuumCyclotomicExactness.exact_through P)
  have e := CyclotomicExactDegree.cyclotomic_degree_phi (Γ := Γ) P (Common.one_le_succ k)
  let F := cyclotomicRow P
  let z := generator p P a
  have read : Γ ⊢[PRAAx] TerminalVacuumCyclotomicMultiplication.rootResidual F (cyclotomicDegree P) p P a ≐
      evaluate (monicValues (coefficientRows F (phi P)) (phi P) (embed scalarZero)) z := by
    unfold TerminalVacuumCyclotomicMultiplication.rootResidual coefficientRows
    ipra_congr (evaluate (monicValues (RationalRowSpanGaussianEmbedding.matrix (var 0) (var 1) one)
      (var 1) (embed scalarZero)) (var 2) : PTm 3) with [.eqRefl F,e,.eqRefl z]
      using [subst_evaluate,GaussianPolynomialMonicCompanion.subst_monicValues,
        RationalRowSpanGaussianEmbedding.subst_matrix,one,subst_embed,subst_scalarZero]
  exact bound_congr read (.eqRefl _) (.eqRefl _) raw

theorem generator_bound (p P a : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (generator p P a) cap one :=
  CharacterRootWrappedProduct.root_sample_bounded p P (rem a P) hP
    (le_of_lt (div_mod_at (x := a) (Common.pos_of_one_le hP)).andE₂)

theorem at_generator (k j p a t : PTm n) (cop : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    let z := generator p P a
    Γ ⊢[PRAAx] distanceBounded (power z j) (evaluate (powers P j) z) (loss P j) (unit t) := by
  intro P z
  let m := phi P
  let C := leading P j
  have hp := Common.one_le_succ (Γ := Γ) k
  have hm := totient_positive P hp
  have u := unit_positive (Γ := Γ) t
  have hr := approximate_stage_evaluation (modulus P) (unitRows m)
    m zero zero (embed scalarZero) z j j cap one (unit t) hm (shape _) (unit_shape _)
    (le_refl _) (generator_bound p P a hp) u (residual k p a t cop late)
  have e := (qmul_congr (source_one m z hm) (.eqRefl (power z j))).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalReciprocal.power_canonical _ _)))
  have d := denominator_positive (Γ := Γ) C
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ u d) u
    (mul_le_mul_left _ (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ d)))
    (distance_congr e (.eqRefl _) (one_mul _) (.eqRefl _) hr)

#print axioms at_generator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
