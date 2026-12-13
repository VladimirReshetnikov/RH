import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendTables

/-! Match each sampled column with the retained expansion before taking the weighted sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (table subst_table fixed subst_fixed context weights family width sites targets addressed)
open MinorAxis (setup)
open MonomialValue (matrixCell subst_matrixCell)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem column_identity (g : Generated M x) (T G C m b L j : PTm 1) (Z W : PTm 2)
    (ok : a.valid (theory M x)) (shape : setup T a.records a.Q ∈ theory M x)
    (addr : addressed T a.records a.Q G C m b ∈ theory M x) :
    let S := sites T a.records a.Q
    let V := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum V r r
    let A := inputs (family T a.records a.Q)
    let B := sampled T a.records a.Q G C m b d Z
    let R := averaged (retained T a.records a.Q Z) W L
    (column (first (slotScalar b S V r) (matrix B W L)) j (slotTerms b S V r) (var 0) ≐
      column (first R (fillingMatrix A r d)) j a.fullWords (var 0)) ∈ theory M x := by
  intro S V r d A B R
  refine column_match g _ _ _ _ _ _ _ _ _ ?_
  intro t _ht
  let z := inst2 Z t (var 0 : PTm 1)
  let Y := table T a.records z a.Q
  have h := sample_column g B (MonomialValue.matrix Y G C m a.Q b d)
    (slotScalar b S V r) j t (slotTerms b S V r) (fun i _ =>
      close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
        (sampled_at T a.records a.Q G C m b d Z i j t))
  have f := sample_weights g (retained T a.records a.Q Z) (fillingMatrix A r d)
    (scales weights (context T a.records z a.Q)) j t a.fullWords (fun v _ =>
      close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
        (retained_weight T a.records a.Q Z t v))
  have ctx := prepend h (prepend f (prepend shape (prepend addr (prepend
    (MinorSite.valid_in_model a g ok) (by simp [Uses] : Uses (theory M x) [])))))
  apply close (maximal M x) ctx
  refine (item ctx 0).eqTrans (Prf.eqTrans ?_ (item ctx 1).eqSymm)
  refine (MonomialValue.matrix_column Y G C m a.Q b S V r j).eqTrans ?_
  exact ImageReadout.network_column T a.records z Y G C m a.Q b S V r j
    (item ctx 2) (item ctx 4) (MinorSource.addressed_samples T a.records z a.Q G C m b _
      (item ctx 2) (item ctx 3))

#print axioms column_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
