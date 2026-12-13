import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsCoefficients

/-! Use the same weights for values of filling polynomials and for their coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial coefficient subst_coefficient
  listHorizon subst_listHorizon bufferDegree subst_bufferDegree degree_le_list_horizon)
open GaussianRationalFiniteGridIdentity (grid gridPoint subst_gridPoint subst_grid)
open GaussianRationalLagrangeCardinals (inverseCoefficient subst_inverseCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (A b r x : PTm n) := pairT (pairT A b) (pairT r x)
ipra_subst data

def scalar (W : PTm 2) (i x : PTm n) := inst2 W i x
ipra_subst scalar [subst_inst2]

def samples (W : PTm 2) : PTm 2 :=
  let u := fstT (sndT (var 1))
  let v := sndT (sndT (var 1))
  qmul (scalar W (var 0) (sndT v))
    (evaluate (rowPolynomial (fstT u) (sndT u) (fstT v) (var 0)) (fstT (var 1)))

def terms (W : PTm 2) : PTm 2 :=
  let u := fstT (sndT (var 1))
  let v := sndT (sndT (var 1))
  qmul (scalar W (var 0) (sndT v))
    (coefficient (rowPolynomial (fstT u) (sndT u) (fstT v) (var 0)) (fstT (var 1)))

theorem sample_at (W : PTm 2) (A b r x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (samples W) i (pairT z (data A b r x)) ≐
      qmul (scalar W i x) (evaluate (rowPolynomial A b r i) z) := by
  ipra_eval [samples,data,subst_scalar,subst_qmul,subst_evaluate,subst_rowPolynomial]

theorem term_at (W : PTm 2) (A b r x e i : PTm n) :
    Γ ⊢[PRAAx] inst2 (terms W) i (pairT e (data A b r x)) ≐
      qmul (scalar W i x) (coefficient (rowPolynomial A b r i) e) := by
  ipra_eval [terms,data,subst_scalar,subst_qmul,subst_coefficient,subst_rowPolynomial]

#print axioms sample_at
#print axioms term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
