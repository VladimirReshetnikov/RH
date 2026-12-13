import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisDirection

/-! The product over all sites factors into the scalar direction factors and the original network sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)
open MinorSite (subst_diagram subst_count subst_radix subst_valid subst_value subst_programData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem directions_product (T D Z Q : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] directions T D Z Q ≐
      qmul (factors T D Q) (MinorSite.product (actions T D Q) D Z Q) := by
  refine Prf.eqTrans ?_ ((product_multiply factorBody minorBody Q (data T D Z)).eqTrans
    (qmul_congr (factor_product _ _ _ _) (minor_product _ _ _ _)))
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] with [h,ok] using [subst_setup,subst_valid,subst_data]
  refine (direction_at _ _ _ _).eqTrans ?_
  exact (site_action _ _ _ _ _ (setup_at _ _ _ _ h hs)
    (MinorSite.valid_at _ _ _ ok hs)).eqTrans
    (qmul_congr (factor_at _ _ _ _).eqSymm (minor_at _ _ _ _).eqSymm)

theorem directions_sum (T D Z Q : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] directions T D Z Q ≐
      qmul (factors T D Q) (MinorSite.sumWords (actions T D Q) D Z Q) :=
  (directions_product _ _ _ _ h ok).eqTrans
    (qmul_congr (.eqRefl _) (MinorSite.product_eq_sum _ _ _ _ ok))

theorem directions_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (let T := var 0
     let D := var 1
     let Z := var 2
     let Q := var 3
     setup T D Q ⟶ MinorSite.valid D Q ⟶ directions T D Z Q ≐
       qmul (factors T D Q) (MinorSite.sumWords (actions T D Q) D Z Q)) :=
  closeUniv 4 (.impI (.impI (directions_sum _ _ _ _ Prf.hyp1 Prf.hyp0)))

#print axioms directions_product
#print axioms directions_sum
#print axioms directions_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
