import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.Chain

/-! # Interchanging a weighted sum of rows with a sum of columns

The table and the row weights have independent parameters. A common
scalar on all row sums comes out of the column sum unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalWeightedFubini

open_ipra
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum)
open RationalFiniteFubini (row column rowSumBody row_sum_at column_sum_at)
open GaussianRationalFubini (rowBody row_entry column_entry)
open RationalKernel (sum_eq)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weighted (A : PTm 3) (w : PTm 2) : PTm 3 :=
  multiply (inst3 A (var 0) (var 1) (fstT (var 2))) (inst2 w (var 0) (sndT (var 2)))

theorem weighted_at (A : PTm 3) (w : PTm 2) (i j z u : PTm n) :
    Γ ⊢[PRAAx] inst3 (weighted A w) i j (pairT z u) ≐
      multiply (inst3 A i j z) (inst2 w i u) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT z u] (weighted A w) ≐ _
  simp only [weighted,subst_multiply,subst_inst3,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val]
  exact multiply_congr (congrInst3 A (.eqRefl _) (.eqRefl _) (fst_pair z u))
    (congrInst2 w (.eqRefl _) (snd_pair z u))

theorem weighted_row (A : PTm 3) (w : PTm 2) (i M z u : PTm n) :
    Γ ⊢[PRAAx] row (weighted A w) i M (pairT z u) ≐
      multiply (row A i M z) (inst2 w i u) := by
  refine Prf.eqTrans ?_ ((sum_homogeneous (rowBody A) M (inst2 w i u) (pairT i z)).eqTrans
    (multiply_commutative _ _))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst2]
  ipra_scope j _ _ shifting [i,z,u]
  rw [← GaussianRationalFubini.row_body_at]
  exact ipra_chain [
    row_entry (weighted A w) i' j (pairT z' u'),
    weighted_at A w i' j z' u',
    multiply_commutative _ _,
    multiply_congr (.eqRefl _) (row_entry A i' j z').eqSymm,
    ← scaled_term (rowBody A) j (inst2 w i' u') (pairT i' z')]

theorem column_of_terms (A : PTm 3) (w b : PTm 2) (j N z u y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      multiply (inst3 A (var 0) (Syn.shift j) (Syn.shift z)) (inst2 w (var 0) (Syn.shift u)) ≐
        inst2 b (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] column (weighted A w) j N (pairT z u) ≐ sum b N y := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  rw [← GaussianRationalFubini.column_body_at]
  exact ipra_chain [column_entry _ _ _ _, weighted_at _ _ _ _ _ _, h.allOpen.wk.impE hi]

theorem exchange (A : PTm 3) (w f g : PTm 2) (N M z u x y c : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ multiply
        (multiply (Syn.shift c) (row A (var 0) (Syn.shift M) (Syn.shift z)))
        (inst2 w (var 0) (Syn.shift u))))
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      column (weighted A w) (var 0) (Syn.shift N) (pairT (Syn.shift z) (Syn.shift u)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum f N x ≐ multiply c (sum g M y) := by
  refine Prf.eqTrans ?_ ((sum_homogeneous (rowSumBody (weighted A w)) N c
    (pairT M (pairT z u))).eqTrans (multiply_congr (.eqRefl _)
      ((RationalFiniteFubini.fubini (weighted A w) N M (pairT z u)).eqTrans ?_)))
  · refine sum_eq _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT]
    ipra_scope i _ _ shifting [M,z,u,c]
    exact ipra_chain [
      rows.allOpen.wk.impE hi,
      multiply_associative _ _ _,
      multiply_congr (.eqRefl _) (weighted_row A w i M' z' u').eqSymm,
      multiply_congr (.eqRefl _) (row_sum_at (weighted A w) i M' (pairT z' u')).eqSymm,
      ← scaled_term (rowSumBody (weighted A w)) i c' (pairT M' (pairT z' u'))]
  · refine sum_eq _ _ _ _ _ ?_
    ipra_enter [hj] using [subst_pairT]
    exact (column_sum_at _ _ _ _).eqTrans (cols.allOpen.wk.impE hj)

#print axioms weighted_at
#print axioms weighted_row
#print axioms column_of_terms
#print axioms exchange

end LeanProofs.IPRA.Analysis.RationalWeightedFubini
