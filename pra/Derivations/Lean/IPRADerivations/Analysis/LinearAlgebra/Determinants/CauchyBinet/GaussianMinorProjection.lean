import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorPolynomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm

/-! # Projection onto the product of the two leading minors

Evaluating the displaced polynomial at zero leaves the initial
selection. Neither factor needs to be nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open PrimeRemainderLocalPolynomialFold (valueBody)
open TerminalRowIncreasing (increasing_rows_bit_cases increasing_word_bit_reflection)
open TerminalRowMultiplicity (digitRows)
open GaussianRationalHorner (evaluate qzero qmul qmul_canonical)
open GaussianRationalReciprocal (powerF power_zero power_succ)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalSingleTerm (sum_single othersZero)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet)
open GaussianInitialMinor (selected_initial minor_initial)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b N s : PTm n}

theorem first_value (A B z : PTm n) (hb : Γ ⊢[PRAAx] le one b) (fit : Γ ⊢[PRAAx] le N b) :
    Γ ⊢[PRAAx] inst2 valueBody (firstWord b N) (pairT (rows A B b N) z) ≐
      qmul (scalarDet A N) (scalarDet B N) := by
  have p := first_initial hb fit
  have on := (increasing_word_bit_reflection _ _ _).iffMpr (increasing_of_initial p)
  refine (kept A B z hb (first_word_lt _ hb) on).eqTrans ?_
  exact (qmul_congr (qmul_congr (selected_initial _ _ _ _ p) (minor_initial _ _ _ p))
    ((congrAp2 powerF (zero_of_initial p) (.eqRefl z)).eqTrans (power_zero z))).eqTrans
      (qmul_one_right _ (qmul_canonical _ _))

theorem other_zero (A B : PTm n) (hb : Γ ⊢[PRAAx] le one b) (fit : Γ ⊢[PRAAx] le N b)
    (hs : Γ ⊢[PRAAx] lt s (pw b N)) (other : Γ ⊢[PRAAx] neg (s ≐ firstWord b N)) :
    Γ ⊢[PRAAx] inst2 valueBody s (pairT (rows A B b N) qzero) ≐ qzero := by
  ipra_cases increasing_rows_bit_cases (digitRows b N s) N as [off,on] with [hb,fit,hs,other]
  · exact skipped A B qzero hs off
  refine (kept A B qzero hb hs on).eqTrans ?_
  have inc := (increasing_word_bit_reflection b N s).iffMp on
  ipra_cases zero_or_succ (exponent b N s) as [hz,hn] with [hb,fit,hs,inc,other]
  · exact .botE _ (other.impE (first_of_zero hb fit hs inc hz))
  exact (qmul_congr (.eqRefl _) ((congrAp2 powerF hn (.eqRefl qzero)).eqTrans
    ((power_succ qzero _).eqTrans (qmul_zero_right _)))).eqTrans (qmul_zero_right _)

/-- The constant term of the normalized determinant, even for singular leading blocks. -/
theorem at_zero (A B : PTm n) (hb : Γ ⊢[PRAAx] le one b) (fit : Γ ⊢[PRAAx] le N b) :
    Γ ⊢[PRAAx] evaluate (polynomial A B b N) qzero ≐ qmul (scalarDet A N) (scalarDet B N) := by
  have only := first_value A B qzero hb fit
  refine (polynomial_evaluation A B b N qzero).eqTrans ((sum_single valueBody _ _ _
    (first_word_lt N hb) ?_ (GaussianRationalHorner.canonical_congr only (qmul_canonical _ _))).eqTrans only)
  unfold othersZero
  ipra_enter [hs,other] with [hb,fit]
  exact other_zero _ _ hb fit hs other

#print axioms first_value
#print axioms other_zero
#print axioms at_zero

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
