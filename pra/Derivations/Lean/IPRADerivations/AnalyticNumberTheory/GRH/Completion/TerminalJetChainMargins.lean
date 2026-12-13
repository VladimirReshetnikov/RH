import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainCovariance

/-! A bounded check of the two margins of a table of exponents.
Its support is homogeneous by natural-number Fubini. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bounded_reflection bit_subst)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def margin (H : PTm 2) (A x N : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  entry (Syn.shift A) (var 0) ≐ inst2 H (var 0) (Syn.shift x))
ipra_subst margin [Syn.subst_shift,Syn.shift_subst]

private def syntaxMargin (H : PTm 2) : BFm 3 :=
  .all (var 2) (.eq (entry (var 1) (var 0)) (inst2 H (var 0) (var 2)))

def marginBit (H : PTm 2) (A x N : PTm n) := bit (syntaxMargin H) ![A,x,N]

@[simp] theorem subst_marginBit {l : ℕ} (σ : Fin n → PTm l) (H : PTm 2) (A x N : PTm n) :
    Syn.subst σ (marginBit H A x N) =
      marginBit H (Syn.subst σ A) (Syn.subst σ x) (Syn.subst σ N) := by
  simp only [marginBit,bit_subst]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem margin_test (H : PTm 2) (A x N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (marginBit H A x N ≐ one) (margin H A x N) := by
  have second : Syn.up ![A,x,N] 2 = Syn.shift x := rfl
  simpa only [second,marginBit,syntaxMargin,margin,formula,Fm.subst_all,Fm.subst_imp,
    Fm.subst_eq,subst_lt,subst_entry,subst_inst2,Syn.subst_var,Syn.shift_var,Syn.up_zero,
    Syn.up_succ,Syn.up_one,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Fin.succ_zero_eq_one]
    using bounded_reflection (Γ := Γ) (syntaxMargin H) ![A,x,N]

theorem margin_cases (H : PTm 2) (A x N : PTm n) :
    Γ ⊢[PRAAx] marginBit H A x N ≐ zero ⋎ marginBit H A x N ≐ one :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases (syntaxMargin H) ![A,x,N]

theorem margin_degree (H : PTm 2) (A x N : PTm n) (h : Γ ⊢[PRAAx] margin H A x N) :
    Γ ⊢[PRAAx] totalDegree A N ≐ ap2 (sumF H) N x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  rw [degree_body_at]
  exact h.allOpen.wk.impE hi

def margins (T : PTm 3) (A B a b x : PTm n) :=
  margin (oB T) A (pairT b x) a ⋏ margin (pB T) B (pairT a x) b
ipra_subst margins

theorem matching_degree (T : PTm 3) (A B a b x : PTm n)
    (h : Γ ⊢[PRAAx] margins T A B a b x) :
    Γ ⊢[PRAAx] totalDegree A a ≐ totalDegree B b :=
  (margin_degree _ _ _ _ h.andE₁).eqTrans
    ((LeanProofs.IPRA.fubini T a b x).eqTrans (margin_degree _ _ _ _ h.andE₂).eqSymm)

#print axioms margin_test
#print axioms margin_degree
#print axioms matching_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
