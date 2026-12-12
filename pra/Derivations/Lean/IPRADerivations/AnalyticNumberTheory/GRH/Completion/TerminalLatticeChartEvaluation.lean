import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDefect
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicEvaluationResidual
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual

/-! Evaluate a rational multiplication matrix on rational samples,
without assuming they are roots. Its exact defect is the defining
polynomial at that sample times the actual discarded Horner prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicEvaluationResidual (quotientValue matrix_pairing_residual)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (monicValues values)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianPolynomialMultiplicationMatrix (matrixPairing pairing_stage_evaluation)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper table table_lookup)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalMetric (qsub)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral integralMatrix integralRow integral_multiply)
open RationalGaussianEmbedding (embed scalarZero embed_congr)
open RationalMonicScalarNorm (multiplicationMatrix embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows specializedMatrix matrix_specialization_at)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup coefficients_length)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ power_embedding subst_power)
open TerminalIndexedMatrix (lift mul sameRow)
open TerminalLocalCoefficient (transfer integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def evalBody : PTm 3 := power (entry (var 2) (var 0)) (var 1)

def vandermonde (T m : PTm n) := table evalBody m m T
def samples (T m : PTm n) := coefficients T m
def point (T m i : PTm n) := entry (samples T m) i
def value (H T m i : PTm n) :=
  evaluate (values (coefficientRows H m) m (embed scalarZero)) (point T m i)
def rootError (F T m i : PTm n) :=
  evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) (point T m i)
def correction (F H T m i j : PTm n) :=
  quotientValue (coefficientRows F m) (coefficientRows H m) m zero zero (embed scalarZero) (point T m i) j

ipra_subst vandermonde
ipra_subst samples
ipra_subst point
ipra_subst value
ipra_subst rootError
ipra_subst correction

theorem vandermonde_at (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (vandermonde T m) i j ≐ power (entry T i) j := by
  refine (table_lookup evalBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [evalBody]

theorem integral_power (p z k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integral p z) :
    Γ ⊢[PRAAx] integral p (power z k) := by
  ipra_induct k (by simp [integral,dvd,neg,Fm.QF]) using [subst_integral,subst_power]
  · exact transfer _ (power_zero _) (integer _ _ hp)
  · ipra_step [ih] with [hp,h] using [Fermat.subst_prime,subst_integral,subst_power]
    exact transfer _ (power_succ _ _) (integral_multiply _ _ _ hp ih h)

def good (p T m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p) (entry (Syn.shift T) (var 0)))
ipra_subst good [subst_integral,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem integral_vandermonde (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] good p T m) :
    Γ ⊢[PRAAx] integralMatrix p (vandermonde T m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,h] using [Fermat.subst_prime,subst_good,subst_vandermonde]
  ipra_scope [i,j] sh Δ shifting [T]
  ipra_specialize h at i as w with [hi] using [good,subst_integral,subst_entry]
  exact transfer _ (vandermonde_at T' _ _ _ hi hj) (integral_power _ _ _ hp w)

theorem read_power (T m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (lift (vandermonde T m) m) i j ≐
      GaussianRationalReciprocal.power (point T m i) j := by
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (vandermonde_at _ _ _ _ hi hj)).eqTrans ((power_embedding _ _).eqTrans ?_))
  unfold point samples
  ipra_rw [coefficient_lookup T m i hi]

theorem lift_vandermonde (T m : PTm n) :
    Γ ⊢[PRAAx] same (lift (vandermonde T m) m) (W (samples T m) m) m m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_vandermonde,subst_samples,TerminalIndexedMatrix.subst_lift]
  refine (read_power _ _ _ _ hi hj).eqTrans ((W_lookup _ _ _ _ hi hj).eqTrans ?_).eqSymm
  exact weight_upper _ _ _ (lt_congr (.eqRefl _) (coefficients_length _ _).eqSymm hi)

theorem pairing (F H T m i j : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift (vandermonde T m) m) (embeddedMatrix F H m) m) i j ≐
      matrixPairing (coefficientRows F m) (coefficientRows H m) m zero zero j (embed scalarZero) (point T m i) := by
  have e : Γ ⊢[PRAAx] same (embeddedMatrix F H m) (specializedMatrix F H m) m m := by
    unfold same sameRow
    ipra_enter [hr,hk] with [h] using [subst_input,RationalMonicScalarNorm.subst_embeddedMatrix,
      RationalMonicVandermondeResidual.subst_specializedMatrix]
    exact matrix_specialization_at _ _ _ _ _ h hr hk
  refine (get (multiply (lift_vandermonde T m) e) hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((product_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans ?_))
  exact (GaussianMonicVandermondeResidual.weighted_stage_at (coefficientRows F m) (coefficientRows H m)
    m zero zero (embed scalarZero) (samples T m) i j h.andE₁ (coefficients_length _ _) hi hj).eqTrans
      (pairing_stage_evaluation _ _ _ _ _ _ _ _ h.andE₁ hj).eqSymm

theorem evaluation_residual (F H T m i j : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] qsub (qmul (value H T m i) (cell (lift (vandermonde T m) m) i j))
      (cell (mul (lift (vandermonde T m) m) (embeddedMatrix F H m) m) i j) ≐
      qmul (rootError F T m i) (correction F H T m i j) := by
  have a := RationalPolynomialMonicNorm.gaussian_input _ _ _ _ _ h
  ipra_rw [read_power T m i j hi hj,pairing F H T m i j h hi hj]
  exact matrix_pairing_residual _ _ _ _ _ _ _ _ a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂ hj

#print axioms integral_vandermonde
#print axioms evaluation_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
