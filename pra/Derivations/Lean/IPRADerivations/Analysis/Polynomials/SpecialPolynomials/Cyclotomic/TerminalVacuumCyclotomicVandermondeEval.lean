import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarCramerBound
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.Evaluation

/-! The native Vandermonde row dot product reads the stored Horner
polynomial at each observation node. The original Cramer bound then
controls each of its stored coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicVandermondeEval

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianCharacteristicFactorBounds (entryBounds)
open GaussianRationalFiberVandermonde (W W_upper subst_W)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRowElimination (rowDot dotData dotBody dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarCramerBound (cost)
open TerminalVacuumCyclotomicEvaluation (coeffBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (C m : PTm n) := sequence coeffBody m (pairT C (pred m))

def valuesBounded (C L m E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ bounded (evaluate (Syn.shift C) (entry (Syn.shift L) (var 0))) (Syn.shift E) (Syn.shift D))

ipra_subst coefficients [PTm.subst_pred]
ipra_subst valuesBounded [Syn.subst_shift,Syn.shift_subst,GaussianRationalHorner.subst_evaluate,subst_bounded,subst_entry]

theorem coefficient_at (C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (coefficients C m) j ≐ coefficient C (pred m) j := by
  refine (sequence_decode coeffBody hj).eqTrans ?_
  simp only [coeffBody,inst2,subst_coefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair C (pred m),snd_pair C (pred m),.eqRefl j] using [subst_coefficient]

theorem value_at (C L m E D i : PTm n) (values : Γ ⊢[PRAAx] valuesBounded C L m E D)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] bounded (evaluate C (entry L i)) E D :=
  .impE (by
    simpa only [valuesBounded,Fm.subst_imp,subst_lt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      subst_bounded,GaussianRationalHorner.subst_evaluate,subst_entry] using values.allE i) hi

/-- Exact correspondence between the matrix's power orientation and
its original Horner coefficient order. -/
theorem row_value (C L m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ m)
    (hL : Γ ⊢[PRAAx] length L ≐ m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] evaluate C (entry L i) ≐ rowDot (W L m) m (coefficients C m) i := by
  let z := entry L i
  have size := Common.pos_of_one_le hm
  have read := evaluate_power_sum C (pred m) z (hC.eqTrans size)
  refine read.eqTrans ((sum_index_congr termBody size.eqSymm (.eqRefl _)).eqTrans ?_)
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hL,hi] using [GaussianRationalPowerExpansion.subst_data,subst_coefficients,
    GaussianRationalRowElimination.subst_dotData,subst_W,subst_entry,subst_length,PTm.subst_pred]
  let N (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := var 0
  have addr := lt_congr (.eqRefl _) hL.eqSymm hi
  have powers := W_upper (N L) (N m) (N i) j hi addr hj
  have entries := coefficient_at (N C) (N m) j hj
  simpa only [z,N,Syn.shift,subst_entry] using
    (term_body_at (N C) (pred (N m)) (entry (N L) (N i)) j).eqTrans
      ((qmul_commutative _ _).eqTrans ((qmul_congr powers.eqSymm entries.eqSymm).eqTrans
        (dot_body_at (W (N L) (N m)) (coefficients (N C) (N m)) (N i) j).eqSymm))

/-- Convert bounds on polynomial values to bounds on all Vandermonde row products. -/
theorem residual_of_values (C L m E D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ m) (hL : Γ ⊢[PRAAx] length L ≐ m)
    (values : Γ ⊢[PRAAx] valuesBounded C L m E D) :
    Γ ⊢[PRAAx] GaussianScalarCramerBound.residual (W L m) (coefficients C m) m E D := by
  unfold GaussianScalarCramerBound.residual
  ipra_enter [hj] with [hm,hC,hL,values] using [subst_valuesBounded,subst_coefficients,subst_W,subst_length,
    GaussianRationalHorner.subst_evaluate,subst_bounded,subst_entry]
  let N (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := var 0
  have read := row_value (N C) (N L) (N m) j hm hC hL hj
  exact bound_congr read (.eqRefl _) (.eqRefl _)
    (value_at (N C) (N L) (N m) (N E) (N D) j values hj)

/-- Smallness of the actual sampled Horner values yields a bound on
 each original coefficient through the matrix's Cramer estimate. -/
theorem coefficient_estimate (C L m B E D R i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ m) (hL : Γ ⊢[PRAAx] length L ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hD : Γ ⊢[PRAAx] le one D) (pay : Γ ⊢[PRAAx] le E (B*D))
    (mat : Γ ⊢[PRAAx] entryBounds (W L m) m B) (det : Γ ⊢[PRAAx] reciprocalBound (W L m) m R)
    (values : Γ ⊢[PRAAx] valuesBounded C L m E D) :
    Γ ⊢[PRAAx] bounded (coefficient C (pred m) i) (cost m B E R) D := by
  let A := W L m
  let v := coefficients C m
  have rows := residual_of_values C L m E D hm hC hL values
  exact bound_congr (coefficient_at C m i hi) (.eqRefl _) (.eqRefl _)
    (GaussianScalarCramerBound.bound A v m B E D R i hi mat hD pay rows det)

#print axioms coefficient_at
#print axioms value_at
#print axioms row_value
#print axioms residual_of_values
#print axioms coefficient_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicVandermondeEval
