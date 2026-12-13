import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainTransfer

/-! The full transpose sum is supported in the degree of the original
homogeneous polynomial. Neither variable count has to be positive. -/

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
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGaussianRealPart (scalar_zero_integer rational_sum_zero)
open RationalIntegerNormalization (normalize_integer)
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_of_zero (P : PTm 2) (N y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 P (var 0) (Syn.shift y) ≐ scalarZero)) :
    Γ ⊢[PRAAx] sum P N y ≐ scalarZero := by
  ipra_induct_upto N using [subst_sum,subst_scalarZero]
  · exact rational_sum_zero _ _
  · ipra_step [ih,hi] using [subst_sum,subst_scalarZero]
    exact (RationalFiniteSum.sum_succ _ _ _).eqTrans
      ((RationalAlgebra.add_congr (.eqRefl _) (h.allOpen.wk.wk.impE hi)).eqTrans
        ((add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _)).eqTrans ih))

variable (A B : PTm 2) (a b M v : PTm 1) (V : ZB)

theorem polynomial_zero (i y : PTm n) (h : Γ ⊢[PRAAx] ZT.eq (V.val i y) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] inst2 (polynomial A a V) i y ≐ scalarZero := by
  rw [polynomial_at]
  refine (normalize_integer _ _ _ (le_refl _) ?_).eqTrans scalar_zero_integer.eqSymm
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq h]
  ipra_close

theorem degree_zero (d i j y : PTm n)
    (h : Γ ⊢[PRAAx] ZT.eq (V.val i y) (ZT.ofNat zero) ⋎
      totalDegree (inst2 A i y) (inst1 a y) ≐ d)
    (ne : Γ ⊢[PRAAx] neg (totalDegree (inst2 B j y) (inst1 b y) ≐ d)) :
    Γ ⊢[PRAAx] inst3 (first (polynomial A a V) (transfer A B a b M v)) i j y ≐ scalarZero := by
  rw [first_at,transfer_at]
  ipra_cases h as [z,degree] with [ne]
  · exact (multiply_congr (polynomial_zero A a V _ _ z) (.eqRefl _)).eqTrans (multiply_zero_left _)
  · refine (multiply_congr (.eqRefl _) (kernel_zero _ _ _ _ _ _ ?_)).eqTrans (multiply_zero_right _)
    exact .impI (ne.wk.impE (Prf.hyp0.eqSymm.eqTrans degree.wk))

theorem transpose_off (d N j y : PTm n)
    (h : Γ ⊢[PRAAx] homogeneous A V a d N y)
    (ne : Γ ⊢[PRAAx] neg (totalDegree (inst2 B j y) (inst1 b y) ≐ d)) :
    Γ ⊢[PRAAx] column (first (polynomial A a V) (transfer A B a b M v)) j N y ≐ scalarZero := by
  refine sum_of_zero _ _ _ ?_
  ipra_enter [hi] with [ne] using [subst_pairT,subst_inst1,subst_inst2,totalDegree]
  rw [← GaussianRationalFubini.column_body_at]
  refine (GaussianRationalFubini.column_entry _ _ _ _).eqTrans ?_
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst1] at e
  exact degree_zero A B a b M v V _ _ _ _ e ne

#print axioms sum_of_zero
#print axioms polynomial_zero
#print axioms degree_zero
#print axioms transpose_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
