import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreePairing

/-! Evaluate the divided-power prefix as a monomial on the transformed
variables times the reciprocal of its multi-index factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (evaluate subst_evaluate qmul subst_qmul)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalPolynomialProduct (product_evaluation)
open GaussianRationalCoefficientScaling (scaled_length evaluation_linearity)
open GaussianRationalPolynomialPowers (power_length)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalJetDivisibility (multiFact subst_multiFact)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divided_value_step (M m b H A i z : PTm n)
    (ih : Γ ⊢[PRAAx] evaluate (dividedPrefix M m b H A i) z ≐
      qmul (reciprocalWeight (multiFact A i)) (evaluate (linearPrefix M m b H A i) z)) :
    Γ ⊢[PRAAx] evaluate (dividedPrefix M m b H A (succ i)) z ≐
      qmul (reciprocalWeight (multiFact A (succ i))) (evaluate (linearPrefix M m b H A (succ i)) z) := by
  refine (evaluate_congr (divided_prefix_step M m b H A i) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (reciprocal_step A i).eqSymm
    (evaluate_congr (linear_prefix_step M m b H A i).eqSymm (.eqRefl _)))
  refine (product_evaluation _ _ _ _ _ (divided_prefix_length M m b H A i)
    ((scaled_length _ _).eqTrans (power_length _ _ _))).eqTrans ?_
  refine (qmul_congr ih (evaluation_linearity _ _ _)).eqTrans ?_
  exact (qmul_shuffle _ _ _ _).eqTrans (qmul_congr (.eqRefl _)
    (product_evaluation _ _ _ _ _ (linear_prefix_length M m b H A i) (power_length _ _ _)).eqSymm)

theorem divided_prefix_value (M m b H A i z : PTm n) :
    Γ ⊢[PRAAx] evaluate (dividedPrefix M m b H A i) z ≐
      qmul (reciprocalWeight (multiFact A i)) (evaluate (linearPrefix M m b H A i) z) := by
  ipra_induct_upto i using [subst_evaluate,subst_dividedPrefix,subst_qmul,subst_reciprocalWeight,
    subst_multiFact,subst_linearPrefix]
  · have base : Γ ⊢[PRAAx] multiFact A zero ≐ one := prod_zero _ _
    ipra_rw [divided_prefix_zero M m b H A,linear_prefix_zero M m b H A,base]
      using [subst_evaluate,subst_qmul,subst_reciprocalWeight]
    exact evaluation_linearity _ _ _
  · ipra_step [ih,_hi] using [subst_evaluate,subst_dividedPrefix,subst_qmul,subst_reciprocalWeight,
      subst_multiFact,subst_linearPrefix]
    exact divided_value_step _ _ _ _ _ _ _ ih

theorem divided_row_value (M m N b e U z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    let A := degreeCounts b e N
    let x := powerVector b z U
    Γ ⊢[PRAAx] evaluate (dividedPrefix M m b (pw b U) A N) z ≐
      qmul (reciprocalWeight (multiFact A N))
        (MonomialValue.monomial (linearApply M x m N) b N e) :=
  (divided_prefix_value _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (linear_row_value _ _ _ _ _ _ _ hb h))

#print axioms divided_value_step
#print axioms divided_prefix_value
#print axioms divided_row_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
