import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDistribute
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularChange

/-! A split conjugation takes I + A to I + gAg⁻¹.
This works before restricting A to the character support. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem plus_congr (p N : PTm n) {a b u v : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] plusWord p N a u ≐ plusWord p N b v := by
  ipra_rw [e,h] using [subst_plusWord]

theorem product_sum (p N s a b c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] product p N s a (addTuples p N s b c) ≐
      addTuples p N s (product p N s a b) (product p N s a c) := by
  refine columns_ext _ _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn) (add_lt _ _ _ _ _ hp hn) ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp] using [subst_column,subst_product,subst_addTuples]
  refine (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans ?_
  refine (image_congr _ _ _ _ (add_column _ _ _ _ _ _ _ hp hl hj)).eqTrans ?_
  refine (act_sum _ _ _ _ _ _ hp).eqTrans (Prf.eqSymm ?_)
  exact (add_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    (plus_congr _ _ (product_column _ _ _ _ _ _ _ hp hl hj) (product_column _ _ _ _ _ _ _ hp hl hj))

theorem sum_product (p N s a b c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] product p N s (addTuples p N s a b) c ≐
      addTuples p N s (product p N s a c) (product p N s b c) := by
  refine columns_ext _ _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn) (add_lt _ _ _ _ _ hp hn) ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp] using [subst_column,subst_product,subst_addTuples]
  refine (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans ?_
  refine (sum_act _ _ _ _ _ _ _ hp hl).eqTrans (Prf.eqSymm ?_)
  exact (add_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    (plus_congr _ _ (product_column _ _ _ _ _ _ _ hp hl hj) (product_column _ _ _ _ _ _ _ hp hl hj))

def affine (p N s a : PTm n) := addTuples p N s (identity p N s) a

ipra_subst affine

theorem affine_change (p N s g a : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] belongs p N s g) :
    let b := reciprocal p N s g
    Γ ⊢[PRAAx] twoSided p N s g b (affine p N s a) ≐ affine p N s (twoSided p N s g b a) := by
  intro b
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine (product_congr p N s (product_sum p N s g (identity p N s) a hp hn) (.eqRefl b)).eqTrans ?_
  refine (sum_product _ _ _ _ _ _ hp hn).eqTrans (add_congr _ _ _ ?_ (.eqRefl _))
  exact (product_congr _ _ _ (right_identity _ _ _ _ hp hn hg.andE₁) (.eqRefl b)).eqTrans
    (right_inverse _ _ _ _ hp hn hg.andE₂)

#print axioms product_sum
#print axioms sum_product
#print axioms affine_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
