import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendBody

/-! Keep the common row factor outside the weighted sum of pullbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open RationalAlgebra (multiply_associative)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem row_match (g : Generated M x) (B : PTm 3) (W F Y : PTm 2) (L i J k : PTm 1)
    (h : ∀ t : PTm 1, lt t L ∈ theory M x →
      (RationalFiniteFubini.row (second F (alongRow B i)) t J (var 0) ≐
        multiply k (inst2 Y t (var 0))) ∈ theory M x) :
    (RationalFiniteFubini.row (second F (matrix B W L)) i J (var 0) ≐
      multiply k (sum (blendBody W Y) L (var 0))) ∈ theory M x := by
  have e : (rowFirst (TerminalJetChain.tensor W F (alongRow B i)) L J (var 0) ≐
      scaledSum (blendBody W Y) L k (var 0)) ∈ theory M x := by
    refine sum_in_model g _ _ _ _ _ ?_
    intro t ht
    have ctx := prepend (h t ht) (by simp [Uses] : Uses (theory M x) [])
    apply close (maximal M x) ctx
    refine (row_sum_at _ _ _ _).eqTrans ((TerminalJetChain.row_value _ _ _ _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (item ctx 0)).eqTrans ?_))
    refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
    unfold RationalFiniteSum.term
    rw [blend_body_at]
    exact (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
  have ctx := prepend e (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  have f := row_exchange (Γ := []) B W F L i J (var 0)
  simp only [slot_inst] at f
  exact f.wk.eqTrans ((item ctx 0).eqTrans (sum_homogeneous _ _ _ _))

#print axioms row_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
