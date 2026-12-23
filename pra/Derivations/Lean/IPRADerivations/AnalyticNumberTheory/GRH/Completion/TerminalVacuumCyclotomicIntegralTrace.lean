import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicOriginalCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumIntegralMatrixTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanDenominators
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsIntegerCompanion

/-! Inverse powers of the cyclotomic generator preserve the integer
representatives, and the exact shifted moments are their multiplication
matrix traces. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicIntegralTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_shape cyclotomic_row_integer)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows rows_congr stage_integer multiplication_matrix_integer)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values_length)
open GaussianRationalFiniteSum (sum_index_congr)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients subst_coefficients degree)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicMultiplicationTrace (matrixTrace)
open TerminalVacuumCyclotomicOrbit (rows row_shape)
open TerminalVacuumCyclotomicOrbitTrace (source_length)
open TerminalVacuumGaussianIntegral (integer subst_integer integer_congr)
open TerminalVacuumIntegralMatrixTrace (embedded_trace_integral)
open TerminalVacuumRamanujanDenominators (integralMoments)
open TerminalVacuumRamanujanSynthesis (subst_numerator)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem phi_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx] le one (phi P) :=
  Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP))

private theorem modulus_shape (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rowShape (cyclotomicRow P) (phi P) zero := by
  have e := cyclotomic_degree_phi P hP
  have shape := cyclotomic_row_shape (Γ := Γ) P
  ipra_eqSubst (rowShape (Syn.shift (cyclotomicRow P)) (var 0) zero : Fm PTm (n+1)) using e,shape

private theorem modulus_integer (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] integerRows (cyclotomicRow P) (phi P) zero := by
  have e := cyclotomic_degree_phi P hP
  have ints := cyclotomic_row_integer (Γ := Γ) P
  ipra_eqSubst (integerRows (Syn.shift (cyclotomicRow P)) (var 0) zero : Fm PTm (n+1)) using e,ints

/-- The actual companion orbit stays in the same integral
cyclotomic module at every finite exponent. -/
theorem orbit_integer (G P j : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (shape : Γ ⊢[PRAAx] rowShape G (phi P) zero) (ints : Γ ⊢[PRAAx] integerRows G (phi P) zero) :
    Γ ⊢[PRAAx] integerRows (rows G P j) (phi P) zero := by
  have stage := stage_integer (cyclotomicRow P) G (phi P) zero zero j
    (phi_positive P hP) (modulus_shape P hP) shape (modulus_integer P hP) ints
  have zeroWidth : Γ ⊢[PRAAx] GaussianPolynomialMultiplicationMatrix.bound zero zero j ≐ zero := by
    unfold GaussianPolynomialMultiplicationMatrix.bound
    ipra_ring
  exact rows_congr (.eqRefl _) zeroWidth stage

/-- The integral shifted element has integral matrix trace and hence
an integral original Ramanujan numerator. -/
theorem numerator_integer (b G k : PTm n) (hk : Γ ⊢[PRAAx] le k (succ b))
    (shape : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (ints : Γ ⊢[PRAAx] integerRows G (phi (succ b)) zero) :
    let P := succ b
    Γ ⊢[PRAAx] integer (numerator coeffBody P k (phi P) (pairT (coefficients G P) (degree P))) := by
  intro P
  let j := monus P k
  let O := rows G P j
  let F := cyclotomicRow P
  let m := phi P
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  have cells := multiplication_matrix_integer F O m (phi_positive P hP)
    (modulus_shape P hP) (row_shape G P j hP shape) (modulus_integer P hP) (orbit_integer G P j hP shape ints)
  have tr : Γ ⊢[PRAAx] integer (matrixTrace O P) :=
    embedded_trace_integral (RationalMonicScalarNorm.multiplicationMatrix F O m) m cells
  exact integer_congr (TerminalVacuumCyclotomicOriginalCoordinate.numerator_eq b G k shape hk).eqSymm tr

/-- The whole family of shifted moment tests is available on the
literal degree and coefficient datum used by conductor clearing. -/
theorem moments_integral (b G : PTm n) (shape : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (ints : Γ ⊢[PRAAx] integerRows G (phi (succ b)) zero) :
    let P := succ b
    let N := degree P
    Γ ⊢[PRAAx] integralMoments coeffBody P (succ N) (pairT (coefficients G P) N) := by
  intro P N
  unfold integralMoments
  ipra_enter [hk] with [shape,ints] using [P,N,subst_numerator,subst_integer,subst_coefficients,
    subst_integerRows,subst_rowShape,degree,phi,subst_ap2,PTm.subst_pred]
  ipra_scope k sh Δ
  let P' := succ (sh b)
  let C := coefficients (sh G) P'
  let N' := degree P'
  let x := pairT C N'
  have hP : Δ ⊢[PRAAx] le one P' := Common.one_le_succ _
  have width : Δ ⊢[PRAAx] succ N' ≐ phi P' := (source_length (sh G) P' hP).eqSymm.eqTrans
    (values_length _ _ _)
  have lifted : Δ ⊢[PRAAx] numerator coeffBody P' k (succ N') x ≐ numerator coeffBody P' k (phi P') x :=
    sum_index_congr _ width (.eqRefl _)
  exact integer_congr lifted (numerator_integer (sh b) (sh G) k (le_of_lt hk) shape ints)

#print axioms orbit_integer
#print axioms moments_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicIntegralTrace
