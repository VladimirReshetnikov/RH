import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicQuarterTurn
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnSquare
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicConductorAction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMonicGenerator

/-! # An integral square root of minus one in a cyclotomic quotient

At a conductor divisible by four take the power X^(P/4). The first
column of its action gives coefficients reduced modulo Φ_P. They stay
integral and their square is −1 also for the normalized generator. -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerScalars
  (integerEntries denominator_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open RationalArithmetic (negative)
open RationalCyclicAction (integralCycle quarter_turn)
open RationalFirstColumnSolver (read subst_read read_entry)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralBlocks (integer_at subst_integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMonicConstant (constant)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialBuffersGaussianEmbedding (normalized)
open RationalPowerColumn (operator operator_change operator_of_regular square_negative_one)
open RationalReducedComposition (normalized_strip_matrix)
open RationalScalarRows (rows shaped)
open RationalStarAlgebraTraceForm (stdCol inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

def imaginaryList (P : PTm n) := read (primitiveAction P (num 4)) (phi P)
ipra_subst imaginaryList [subst_read,subst_primitiveAction,phi]

theorem imaginary_length (P : PTm n) : Γ ⊢[PRAAx] length (imaginaryList P) ≐ phi P :=
  sequence_length _ _ _

theorem imaginary_integers
    (cycle : Γ ⊢[PRAAx] integralCycle (baseTable P) (stdCol (phi P) zero)
      (primitiveAction P (num 4)) (phi P) (num 4)) :
    Γ ⊢[PRAAx] integerEntries (imaginaryList P) (phi P) := by
  have h := cycle.andE₂.andE₁
  unfold integerEntries
  ipra_enter [hi] with [h] using [subst_integerRect,subst_primitiveAction,subst_imaginaryList,phi]
  have hi' := slot_range _ _ hi
  exact (denominator_congr (read_entry _ _ _ hi)).eqTrans
    (integer_at h hi' (le_trans (Common.one_le_succ _) hi))

theorem imaginary_operator (hP : Γ ⊢[PRAAx] le one P)
    (cycle : Γ ⊢[PRAAx] integralCycle (baseTable P) (stdCol (phi P) zero)
      (primitiveAction P (num 4)) (phi P) (num 4)) :
    let m := phi P
    let F := rows (normalized (coefficientList P) m) m
    Γ ⊢[PRAAx] matEq (operator F (rows (imaginaryList P) m) m)
      (primitiveAction P (num 4)) m m := by
  have hm := phi_positive hP
  refine operator_of_regular hm (shaped _ _) cycle.andE₁ ?_
  exact inRegAlg_congr_matEq
    (operator_change _ hm (modulus_data hP).andE₂ (shaped _ _) (normalized_strip_matrix _ _).eqSymm)
    (op_regular _ hP)

theorem imaginary_square (hP : Γ ⊢[PRAAx] le one P)
    (cycle : Γ ⊢[PRAAx] integralCycle (baseTable P) (stdCol (phi P) zero)
      (primitiveAction P (num 4)) (phi P) (num 4)) :
    let m := phi P
    let F := rows (normalized (coefficientList P) m) m
    let J := rows (imaginaryList P) m
    Γ ⊢[PRAAx] matEq (productRemainder F J J m) (constant (negative scalarOne) m) m one :=
  square_negative_one (phi_positive hP) (sequence_length _ _ _) (shaped _ _)
    (imaginary_operator hP cycle) (quarter_turn cycle)

#print axioms subst_imaginaryList
#print axioms imaginary_length
#print axioms imaginary_integers
#print axioms imaginary_operator
#print axioms imaginary_square

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GRH.CyclotomicRowsIntegerScalars (integerEntries)
open CyclotomicPowerColumn (coefficientList imaginaryList imaginary_integers imaginary_square)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (matEq)
open RationalMonicConstant (constant)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialBuffersGaussianEmbedding (normalized)
open RationalScalarRows (rows)
open Totient (phi)

variable {D : PRAModel} {x : D.V} {P : PTm 1}

theorem Conductor.four_dvd (c : Conductor D x P) : dvd (num 4) P ∈ theory D x := by
  obtain ⟨a,N,_,_,_,eq⟩ := c
  ipra_derive [eq]
  ipra_rw [pw_succ two (succ a),pw_succ two a] at eq
  exact dvd_of_multiple (k := pw two a*N) (eq.eqSymm.eqTrans (by ipra_ring))

theorem Conductor.imaginary_unit (c : Conductor D x P) :
    let m := phi P
    let F := rows (normalized (coefficientList P) m) m
    let J := rows (imaginaryList P) m
    (integerEntries (imaginaryList P) m ⋏
      matEq (productRemainder F J J m) (constant (negative scalarOne) m) m one) ∈ theory D x := by
  ipra_derive [h2 := c.two_le, cycle := c.primitive_cycle c.four_dvd]
  exact .andI (imaginary_integers cycle) (imaginary_square (le_trans Common.one_le_two h2) cycle)

#print axioms Conductor.four_dvd
#print axioms Conductor.imaginary_unit

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
