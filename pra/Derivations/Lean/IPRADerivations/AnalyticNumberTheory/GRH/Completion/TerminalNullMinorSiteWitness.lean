import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand

/-! Bounded search extracts a valid retained word with both factors nonzero from a nonzero action product. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalNonzeroSummand (firstNonzero subst_firstNonzero first_nonzero_of_sum)
open GaussianRationalTupleExpansion (choiceProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def witness (X D Z Q : PTm n) :=
  firstNonzero sumBody (pw (retainedBase D Q) Q) (sumData X D Z Q)
ipra_subst witness

def contributes (X D Z Q w : PTm n) :=
  let B := retainedBase D Q
  lt w (pw B Q) ⋏ retainedFits Q B D w ⋏
    neg (wordWeight X D Q B w ≐ qzero) ⋏ neg (wordValue D Z Q B w ≐ qzero)
ipra_subst contributes

theorem contribution (X D Z Q w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw (retainedBase D Q) Q))
    (live : Γ ⊢[PRAAx] neg (inst2 sumBody w (sumData X D Z Q) ≐ qzero)) :
    Γ ⊢[PRAAx] contributes X D Z Q w := by
  have e := sum_body_at (Γ := Γ) X D Z Q w
  have h : Γ ⊢[PRAAx] neg (wordWeight X D Q (retainedBase D Q) w ≐ qzero) := by
    exact .impI (.impE live.wk (e.wk.eqTrans
      ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))))
  refine .andI hw (.andI (weight_fits _ _ _ _ _ h) (.andI h ?_))
  exact .impI (.impE live.wk (e.wk.eqTrans
    ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))

theorem witness_spec (X D Z Q : PTm n) (ok : Γ ⊢[PRAAx] valid D Q)
    (live : Γ ⊢[PRAAx] neg (product X D Z Q ≐ qzero)) :
    Γ ⊢[PRAAx] contributes X D Z Q (witness X D Z Q) := by
  have h : Γ ⊢[PRAAx] neg (sumWords X D Z Q ≐ qzero) :=
    .impI (.impE live.wk ((product_eq_sum _ _ _ _ ok).wk.eqTrans Prf.hyp0))
  have e := first_nonzero_of_sum sumBody (pw (retainedBase D Q) Q) (sumData X D Z Q) h
  exact contribution _ _ _ _ _ e.andE₁ e.andE₂

theorem witness_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (let X := var 0
     let D := var 1
     let Z := var 2
     let Q := var 3
     valid D Q ⟶ neg (product X D Z Q ≐ qzero) ⟶ contributes X D Z Q (witness X D Z Q)) :=
  closeUniv 4 (.impI (.impI (witness_spec _ _ _ _ Prf.hyp1 Prf.hyp0)))

#print axioms contribution
#print axioms witness_spec
#print axioms witness_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
