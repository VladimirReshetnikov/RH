import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainTable

/-! The common matrix of divided powers. The sum runs over all
v^(a*b) codes of a by b tables, and only tables with the prescribed
margins can contribute. In particular distinct total degrees decouple. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open RationalArithmetic (select select_zero select_one)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalFillingKronecker (totalDegree)
open TerminalJetExponential (add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def onRows (A a b v w : PTm n) := marginBit (oB table) A (pairT b (data b v w)) a
def onCols (B a b v w : PTm n) := marginBit (pB table) B (pairT a (data b v w)) b
ipra_subst onRows
ipra_subst onCols

def selected (M A B a b v w : PTm n) :=
  select (onRows A a b v w) scalarZero
    (select (onCols B a b v w) scalarZero (weight M v w (a*b)))
ipra_subst selected [select]

theorem selected_at (M A B a b v w : PTm n) (ok : Γ ⊢[PRAAx] accepts A B a b v w) :
    Γ ⊢[PRAAx] selected M A B a b v w ≐ weight M v w (a*b) :=
  (select_one _ _ _ ((margin_test _ _ _ _).iffMpr ok.andE₁)).eqTrans
    (select_one _ _ _ ((margin_test _ _ _ _).iffMpr ok.andE₂))

theorem selected_zero (M A B a b v w : PTm n)
    (bad : Γ ⊢[PRAAx] neg (accepts A B a b v w)) :
    Γ ⊢[PRAAx] selected M A B a b v w ≐ scalarZero := by
  ipra_cases (margin_cases (oB table) A (pairT b (data b v w)) a) as [no,yes] with [bad]
  · exact select_zero _ _ _ no
  · refine (select_one _ _ _ yes).eqTrans ?_
    ipra_cases (margin_cases (pB table) B (pairT a (data b v w)) b) as [no,ok] with [bad,yes]
    · exact select_zero _ _ _ no
    · exact .botE _ (bad.impE (.andI ((margin_test _ _ _ _).iffMp yes)
        ((margin_test _ _ _ _).iffMp ok)))

private def raw : PTm 7 :=
  selected (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)

def selectedBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) raw

def parameters (M A B a b v : PTm n) := pairT M (pairT A (pairT B (pairT a (pairT b v))))
ipra_subst parameters

theorem body_at (M A B a b v w : PTm n) :
    Γ ⊢[PRAAx] inst2 selectedBody w (parameters M A B a b v) ≐ selected M A B a b v w := by
  refine (subst_pairVector_eq (k := 5) raw w ![M,A,B,a,b,v]).eqTrans ?_
  unfold raw
  rw [subst_selected]
  simp only [Syn.subst_var]
  exact .eqRefl _

def tableSum (M A B a b v t : PTm n) := sum selectedBody t (parameters M A B a b v)
ipra_subst tableSum

def kernel (M A B a b v : PTm n) := tableSum M A B a b v (pw v (a*b))
ipra_subst kernel

theorem prefix_step (M A B a b v t : PTm n) :
    Γ ⊢[PRAAx] tableSum M A B a b v (succ t) ≐
      RationalArithmetic.add (tableSum M A B a b v t) (selected M A B a b v t) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans
    (RationalAlgebra.add_congr (.eqRefl _) (body_at _ _ _ _ _ _ _))

private theorem off_degree (M A B a b v t : PTm n)
    (ne : Γ ⊢[PRAAx] neg (totalDegree A a ≐ totalDegree B b)) :
    Γ ⊢[PRAAx] tableSum M A B a b v t ≐ scalarZero := by
  ipra_induct_upto t using [subst_tableSum,subst_scalarZero]
  · exact RationalGaussianRealPart.rational_sum_zero _ _
  · ipra_step [ih,_hi] with [ne] using [subst_tableSum,subst_scalarZero,totalDegree]
    refine (prefix_step _ _ _ _ _ _ _).eqTrans ?_
    refine (RationalAlgebra.add_congr (.eqRefl _) (selected_zero _ _ _ _ _ _ _ ?_)).eqTrans
      ((add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _)).eqTrans ih)
    exact .impI (ne.wk.impE (matching_degree _ _ _ _ _ _ Prf.hyp0))

theorem kernel_zero (M A B a b v : PTm n)
    (ne : Γ ⊢[PRAAx] neg (totalDegree A a ≐ totalDegree B b)) :
    Γ ⊢[PRAAx] kernel M A B a b v ≐ scalarZero :=
  off_degree _ _ _ _ _ _ _ ne

#print axioms selected_at
#print axioms selected_zero
#print axioms body_at
#print axioms prefix_step
#print axioms kernel_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
