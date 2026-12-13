import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionFactor

/-! Commute the source coefficient contraction with the sum over coordinate words. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData tuple_body_at expansion_total rowProduct subst_rowProduct)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (column columnBody row rowBody column_entry row_entry fubini
  column_sum_at row_sum_at rowFirst columnFirst subst_column)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (G K : PTm 3) (j : PTm 1)

theorem grid_column_times (v T x : PTm n) :
    Γ ⊢[PRAAx] column (gridTimes G K j) v T x ≐
      qmul (embed (inst3 K v (inst1 j x) x)) (column G v T x) := by
  unfold column
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_embed,subst_inst3,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm)
  rw [grid_times_at]
  exact qmul_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm

def gridRead (L : PTm 2) (T N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ embed (inst2 L (var 0) (Syn.shift x)) ≐
    column G (var 0) (Syn.shift T) (Syn.shift x))

theorem grid_action (L : PTm 2) (T N x : PTm n) (h : Γ ⊢[PRAAx] gridRead G L T N x) :
    Γ ⊢[PRAAx] embed (RationalFiniteFubini.column (TerminalJetChain.first L K) (inst1 j x) N x) ≐
      rowFirst (gridTimes G K j) T N x := by
  refine (embed_sum _ _ _).eqTrans (Prf.eqTrans ?_ (GaussianRationalFubini.fubini _ _ _ _).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hv] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.column_sum_body_at]
  have e (f : PTm 2) (i y : PTm (n+1)) :
      inst2 (embedBody f) i y = embed (inst2 f i y) := by simp only [embedBody,inst2,subst_embed]
  rw [e]
  refine (embed_congr (column_entry _ _ _ _)).eqTrans (Prf.eqTrans ?_ (column_sum_at _ _ _ _).eqSymm)
  rw [TerminalJetChain.first_at]
  refine (embed_multiply _ _).eqTrans ((qmul_commutative _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (h.allOpen.wk.impE hv)).eqTrans
    (grid_column_times _ _ _ _ _ _).eqSymm

#print axioms grid_column_times
#print axioms grid_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
