import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularIdentity

/-! Prove the monoid laws on the ambient tuple words by reading
one column at a time. Multiplication by a tuple of permutations
also cancels on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image_congr (p N a l : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] act p N a l u ≐ act p N a l v := by
  ipra_rw [e] using [subst_act]

theorem column_congr (p N l j : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] column p N a l j ≐ column p N b l j := by
  ipra_rw [e] using [subst_column]

theorem product_congr (p N s : PTm n) {a b c d : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (f : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] product p N s a c ≐ product p N s b d := by
  ipra_rw [e,f] using [subst_product]

theorem product_assoc (p N s a b c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] product p N s (product p N s a b) c ≐ product p N s a (product p N s b c) := by
  refine columns_ext _ _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn) (product_lt _ _ _ _ _ hp hn) ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp] using [subst_column,subst_product]
  refine (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    ((composition _ _ _ _ _ _ _ hp hl).eqTrans (Prf.eqSymm ?_))
  exact (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    (image_congr _ _ _ _ (product_column _ _ _ _ _ _ _ hp hl hj))

theorem left_identity (p N s a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a (volume p N s)) :
    Γ ⊢[PRAAx] product p N s (identity p N s) a ≐ a := by
  refine columns_ext _ _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn) ha ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp] using [subst_column,subst_product,subst_identity]
  exact (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    (identity_action _ _ _ _ _ hp hl (column_lt _ _ _ _ _ hp))

theorem right_identity (p N s a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a (volume p N s)) :
    Γ ⊢[PRAAx] product p N s a (identity p N s) ≐ a := by
  refine columns_ext _ _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn) ha ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp] using [subst_column,subst_product,subst_identity]
  exact (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    ((image_congr _ _ _ _ (identity_column _ _ _ _ _ hp hl hj)).eqTrans (act_unit _ _ _ _ _ hp hj))

theorem cancel_left (p N s a b c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] allPermute p N s a)
    (hb : Γ ⊢[PRAAx] lt b (volume p N s)) (hc : Γ ⊢[PRAAx] lt c (volume p N s))
    (e : Γ ⊢[PRAAx] product p N s a b ≐ product p N s a c) : Γ ⊢[PRAAx] b ≐ c := by
  refine columns_ext _ _ _ _ _ hp hn hb hc ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp,ha,e] using [subst_column,subst_product,subst_allPermute]
  refine injective _ _ _ _ _ _ hp (regular_at _ _ _ _ _ hp ha hl)
    (column_lt _ _ _ _ _ hp) (column_lt _ _ _ _ _ hp) ?_
  exact (product_column _ _ _ _ _ _ _ hp hl hj).eqSymm.eqTrans
    ((column_congr _ _ _ _ e).eqTrans (product_column _ _ _ _ _ _ _ hp hl hj))

#print axioms product_assoc
#print axioms left_identity
#print axioms right_identity
#print axioms cancel_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
