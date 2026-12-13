import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedSearch

/-! A rejected retained word indexes a zero column before applying the
Schur row. No assumption on the signed lifts is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_right)
open RationalGaussianRealPart (real_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rejected_change (X Q D E i v : PTm n)
    (bad : Γ ⊢[PRAAx] neg (firstRejected Q E X v ≐ Q)) :
    Γ ⊢[PRAAx] changeProduct X Q D E i v ≐ qzero := by
  have spec := Search.search_spec (Γ := Γ) (f := retainedGapBody) Q zero (pairT E (pairT X v))
  ipra_cases (lt_or_eq_of_le spec.andE₁) as [hs,eq] with [spec,bad]
  · have hit := spec.andE₂.andE₁.impE hs
    exact change_product_bad_column X Q D E i v _ hs ((retained_gap_body E X v _).eqSymm.eqTrans hit)
  · exact .botE _ (bad.impE eq)

theorem rejected_column (X Q D E : PTm 1) (L : PTm 2) (v N x : PTm n)
    (bad : Γ ⊢[PRAAx] neg (firstRejected (inst1 Q x) (inst1 E x) (inst1 X x) v ≐ inst1 Q x)) :
    Γ ⊢[PRAAx] RationalFiniteFubini.column
      (TerminalJetChain.first L (guardWord Q D X (basisMatrix X Q D E))) v N x ≐ scalarZero := by
  refine TerminalJetChain.sum_of_zero _ _ _ ?_
  ipra_enter [_hi] with [bad] using [subst_pairT,subst_firstRejected,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (GaussianRationalFubini.column_entry _ _ _ _).eqTrans ?_
  rw [TerminalJetChain.first_at]
  refine (multiply_congr (.eqRefl _) ?_).eqTrans (multiply_zero_right _)
  refine (basis_unchanged _ _ _ _ _ _ _).eqTrans ?_
  rw [basis_matrix_at]
  exact (congrFst (rejected_change _ _ _ _ _ _ bad)).eqTrans real_zero

theorem FamilyNetwork.rejected_schur {M : PRAModel} {x : M.V}
    (a : FamilyNetwork 1) (f : ZB) (y v : PTm 1) (bad : a.fullFits v ∉ theory M x) :
    (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0) ≐ scalarZero) ∈ theory M x := by
  have h : neg (retainedFits a.Q a.fullBase a.records v) ∈ theory M x := bad
  have use := prepend h (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) use
  unfold schurPolynomial
  rw [column_action_at,slot_inst]
  exact rejected_column a.records a.Q a.base a.fullBase _ _ _ _ (by
    simp only [slot_inst]
    exact first_rejected_ne _ _ _ _ (item use 0))

#print axioms rejected_change
#print axioms rejected_column
#print axioms FamilyNetwork.rejected_schur

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
