import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedPolynomial

/-! Read one row of the common table using the same power products
as evaluateRows. The table exponent is a column index. Its weight
uses the original polynomial horizon, including on the padded tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon
  subst_fillingPolynomial subst_fillingHorizon)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowLiftWeight : PTm 2 :=
  let u := fstT (var 1)
  let r := sndT (sndT (var 1))
  integerLift (pw (fstT (fstT u)) (succ (sndT (sndT u))))
    (cell (fstT (sndT r)) (fstT r) (var 0))

def evaluateRow (p F S H J b v B N L i : PTm n) :=
  weightedVector rowLiftWeight evalPower (pw p (succ H)) F L (evalData p F S H J b v i B N)
ipra_subst evaluateRow [subst_weightedVector,subst_evalData]

theorem row_lift_weight (p F S H J b v B N i j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowLiftWeight j (evalData p F S H J b v i B N) ≐
      integerLift (pw p (succ H)) (cell B i j) := by
  ipra_eval [rowLiftWeight,evalData,subst_integerLift,subst_cell]

theorem table_row_weights (p F S H J b v R d N M i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let B := coefficientTable R b d N M
    Γ ⊢[PRAAx] liftedCoefficients rowLiftWeight (pw p (succ H)) (succ M)
      (evalData p F S H J b v i B N) (fillingPolynomial (entry R i) b d) (fillingHorizon (entry R i) b d) := by
  dsimp only
  unfold liftedCoefficients
  ipra_enter [hj] with [hi] using [subst_evalData,subst_coefficientTable,subst_fillingPolynomial,
    subst_fillingHorizon,subst_entry]
  ipra_scope j sh Δ shifting [p,F,S,H,J,b,v,R,d,N,M,i]
  refine (row_lift_weight p' F' S' H' J' b' v' _ N' i' j).eqTrans ?_
  ipra_rw [coefficient_table_at R' b' d' N' M' i' j hi (Order.le_of_lt_succ hj)] using [subst_integerLift]

theorem evaluate_table_row (p F S H J b v R d N M i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le (succ M) (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J * succ M) F)
    (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] le (fillingHorizon (entry R i) b d) M) :
    Γ ⊢[PRAAx] evaluateRow p F S H J b v (coefficientTable R b d N M) N (succ M) i ≐
      polynomialVector (pw p (succ H)) F (pw p J)
        (fillingPolynomial (entry R i) b d) (fillingHorizon (entry R i) b d) :=
  spaced_polynomial rowLiftWeight evalPower _ _ _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) fit
    (eval_spaced p F S H J b v i _ N (succ M) hp hb hl fit) (Order.lt_succ_of_le hd)
    (table_row_weights p F S H J b v R d N M i hi)

#print axioms row_lift_weight
#print axioms table_row_weights
#print axioms evaluate_table_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
