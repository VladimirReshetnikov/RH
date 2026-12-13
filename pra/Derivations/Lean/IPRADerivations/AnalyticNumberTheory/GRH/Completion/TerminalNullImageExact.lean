import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageRecovery

/-! Choose a common bound covering the output, every input row and the requested exponent. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_degree (P L e : PTm n) (len : Γ ⊢[PRAAx] length P ≐ succ L) :
    Γ ⊢[PRAAx] coefficient P e ≐ exponentCoefficient P L e := by
  have deg : Γ ⊢[PRAAx] bufferDegree P ≐ L := (congrPred len).eqTrans (pred_succ _)
  change Γ ⊢[PRAAx] exponentCoefficient P (bufferDegree P) e ≐ _
  ipra_rw [deg] using [subst_exponentCoefficient]

def limit (A b r N L e : PTm n) := L + listHorizon A b r N + e
ipra_subst limit [subst_listHorizon]

theorem exact_coefficient (W : PTm 2) (A b r x N P L e : PTm n)
    (len : Γ ⊢[PRAAx] length P ≐ succ L)
    (canon : Γ ⊢[PRAAx] canonical (exponentCoefficient P L e))
    (h : Γ ⊢[PRAAx] onGrid W A b r x N P (limit A b r N L e)) :
    Γ ⊢[PRAAx] exponentCoefficient P L e ≐ sum (terms W) N (pairT e (data A b r x)) := by
  have deg : Γ ⊢[PRAAx] bufferDegree P ≐ L := (congrPred len).eqTrans (pred_succ _)
  refine (recode_eq _ canon).eqSymm.eqTrans ((recode_congr (read_degree _ _ _ len).eqSymm).eqTrans ?_)
  refine recover _ _ _ _ _ _ _ _ _ (len.eqTrans (congrSucc deg.eqSymm)) ?_ ?_ ?_ h
  · exact le_congr deg.eqSymm (.eqRefl _) (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact le_trans (le_add_left _ _) (le_add_right _ _)
  · exact le_add_left _ _

#print axioms read_degree
#print axioms exact_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
