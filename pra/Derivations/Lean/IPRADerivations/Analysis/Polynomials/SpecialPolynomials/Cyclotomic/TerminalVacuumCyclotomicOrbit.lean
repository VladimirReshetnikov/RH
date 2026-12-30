import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.Exactness
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicEmbeddingTrace
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialMonicNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationResidualBound

/-! The actual rational companion orbit multiplies by a power of the
cyclotomic generator at every primitive observation, with cofinal error. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicRow cyclotomic_row_shape)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPolynomialMonicCompanion (rowShape values monicValues subst_monicValues)
open GaussianPolynomialMultiplicationResidualBound (leadingRows approximate_stage_evaluation)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate subst_evaluate qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (power)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients)
open TerminalVacuumCyclotomicPowers (generator cap)
open TerminalVacuumCyclotomicResidualClock (clock)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (stage targetStage stage_profile)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (G P j : PTm n) := stage (cyclotomicRow P) G (phi P) zero zero j
def leading (G P j : PTm n) :=
  let m := phi P
  leadingRows (GaussianPolynomialMultiplicationMatrix.data (coefficientRows (cyclotomicRow P) m)
    (coefficientRows G m) m zero zero) (embed scalarZero) j

def error (G P j : PTm n) := size (leading G P j) cap j

ipra_subst rows [subst_cyclotomicRow,RationalPolynomialMultiplicationMatrixGaussianEmbedding.subst_stage,phi,subst_ap2]
ipra_subst leading [subst_cyclotomicRow,RationalMonicVandermondeResidual.subst_coefficientRows,phi,subst_ap2,
  GaussianPolynomialMultiplicationMatrix.subst_data,GaussianPolynomialMultiplicationResidualBound.subst_leadingRows,
  RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero]
ipra_subst error [subst_leading,GaussianRationalVariableHornerBudget.subst_size,cap,pw,subst_ap2]

private theorem source_shape (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rowShape (cyclotomicRow P) (phi P) zero := by
  have degree := cyclotomic_degree_phi P hP
  have original := cyclotomic_row_shape (Γ := Γ) P
  ipra_eqSubst (rowShape (Syn.shift (cyclotomicRow P)) (var 0) zero : Fm PTm (n+1)) using degree,original

private theorem source_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (phi P) := Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP))

/-- Each companion stage remains a valid scalar power-basis operand. -/
theorem row_shape (G P j : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hG : Γ ⊢[PRAAx] rowShape G (phi P) zero) :
    Γ ⊢[PRAAx] rowShape (rows G P j) (phi P) zero := by
  have original : Γ ⊢[PRAAx] rowShape (rows G P j) (phi P) (GaussianPolynomialMultiplicationMatrix.bound zero zero j) :=
    (stage_profile (cyclotomicRow P) G (phi P) zero zero j
    (source_positive P hP) (source_shape P hP) hG).andE₁
  have width : Γ ⊢[PRAAx] GaussianPolynomialMultiplicationMatrix.bound zero zero j ≐ zero := by
    unfold GaussianPolynomialMultiplicationMatrix.bound
    ipra_ring
  ipra_eqSubst (rowShape (Syn.shift (rows G P j)) (Syn.shift (phi P)) (var 0) : Fm PTm (n+1)) using width,original

/-- The Gaussian Horner evaluation of the stored rational orbit is
exactly the evaluation of the corresponding Gaussian companion stage. -/
theorem value_read (G P j y : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hG : Γ ⊢[PRAAx] rowShape G (phi P) zero) :
    Γ ⊢[PRAAx] evaluate (coefficients (rows G P j) P) y ≐
      evaluate (values (targetStage (cyclotomicRow P) G (phi P) zero zero j) (phi P) (embed scalarZero)) y := by
  let F := cyclotomicRow P
  let m := phi P
  let b := GaussianPolynomialMultiplicationMatrix.bound zero zero j
  let O := rows G P j
  let H := targetStage F G m zero zero j
  have prof := stage_profile F G m zero zero j (source_positive P hP) (source_shape P hP) hG
  have hH : Γ ⊢[PRAAx] rowShape H m b :=
    GaussianPolynomialMultiplicationMatrix.stage_shape _ _ m zero zero j
      (RationalBivariateGaussianEmbedding.embedded_row_shape G m zero)
  have width : Γ ⊢[PRAAx] zero ≐ b := by unfold b GaussianPolynomialMultiplicationMatrix.bound; ipra_ring
  exact (CyclotomicRowsProductDecomposition.embedded_evaluation_congr y (.eqRefl O) (.eqRefl m) width).eqTrans
    (CyclotomicRowsProductDecomposition.embedded_rows_evaluation O H m b scalarZero y prof.andE₁ hH prof.andE₂)

private theorem monic_at (k p a t : PTm n) (cop : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    let m := phi P
    Γ ⊢[PRAAx] bounded (evaluate (monicValues (coefficientRows (cyclotomicRow P) m) m (embed scalarZero))
      (generator p P a)) one (unit t) := by
  intro P m
  have raw := TerminalVacuumCyclotomicNativeResidual.residual k p a t cop late
    (TerminalVacuumCyclotomicExactness.exact_through P)
  have degree := cyclotomic_degree_phi (Γ := Γ) P (Common.one_le_succ k)
  let F := cyclotomicRow P
  let z := generator p P a
  have same : Γ ⊢[PRAAx] TerminalVacuumCyclotomicMultiplication.rootResidual F (cyclotomicDegree P) p P a ≐
      evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) z := by
    unfold TerminalVacuumCyclotomicMultiplication.rootResidual coefficientRows
    ipra_congr (evaluate (monicValues (RationalRowSpanGaussianEmbedding.matrix (var 0) (var 1) one)
      (var 1) (embed scalarZero)) (var 2) : PTm 3) with [.eqRefl F,degree,.eqRefl z]
      using [subst_evaluate,subst_monicValues,RationalRowSpanGaussianEmbedding.subst_matrix,one,
        RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero]
  exact GaussianRationalReciprocal.bound_congr same (.eqRefl _) (.eqRefl _) raw

/-- At any late original phase, the value of the complete companion
orbit differs from the source evaluation times the generator power
by a dyadic error with a computed numerator. -/
theorem value_distance (k G j p a t : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero)
    (cop : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    let z := generator p P a
    Γ ⊢[PRAAx] distanceBounded (qmul (evaluate (coefficients G P) z) (power z j))
      (evaluate (coefficients (rows G P j) P) z) (error G P j) (unit t) := by
  intro P z
  let m := phi P
  let F := cyclotomicRow P
  let C := leading G P j
  have hP := Common.one_le_succ (Γ := Γ) k
  have hm := source_positive P hP
  have rootBound : Γ ⊢[PRAAx] bounded z cap one :=
    CharacterRootWrappedProduct.root_sample_bounded p P (rem a P) hP
      (le_of_lt (div_mod_at (x := a) (Common.pos_of_one_le hP)).andE₂)
  have u := unit_positive (Γ := Γ) t
  have d := denominator_positive (Γ := Γ) C
  have stageErr := approximate_stage_evaluation (coefficientRows F m) (coefficientRows G m)
    m zero zero (embed scalarZero) z j j cap one (unit t) hm
    (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape G m zero)
    (le_refl _) rootBound u (monic_at k p a t cop late)
  have raw := distance_congr (.eqRefl _) (value_read G P j z hP hG).eqSymm (one_mul _)
    (.eqRefl _) stageErr
  have pay : Γ ⊢[PRAAx] le (error G P j*unit t) (error G P j*(unit t*denominator C)) :=
    Common.mul_le_mul (le_refl _) (le_congr (Common.mul_one_right (unit t)) (.eqRefl _) (mul_le_mul_left _ d))
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ u d) u pay raw

#print axioms row_shape
#print axioms value_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicOrbit
