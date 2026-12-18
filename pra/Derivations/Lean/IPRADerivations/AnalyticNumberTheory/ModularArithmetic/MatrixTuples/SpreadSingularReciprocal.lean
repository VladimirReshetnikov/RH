import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularLaws

/-! Form the inverse matrix by applying the vector preimage
program to the coordinate vectors. Cancellation on the left
gives the reverse product without a second search. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def solveBody : PTm 2 :=
  let z := var 1
  let p := fstT (fstT z)
  let N := sndT (fstT z)
  preimage p N (fstT (sndT z)) (sndT (sndT z)) (unitVector p N (var 0))

def reciprocal (p N s a : PTm n) := build solveBody p N s a

ipra_subst reciprocal

theorem solve_at (p N a l j : PTm n) :
    Γ ⊢[PRAAx] inst2 solveBody j (args p N a l) ≐ preimage p N a l (unitVector p N j) := by
  unfold args
  ipra_eval [solveBody,subst_preimage,subst_unitVector]

theorem reciprocal_lt (p N s a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (reciprocal p N s a) (volume p N s) := build_lt _ _ _ _ _ hp hn

theorem solve_column (p N s a l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] allPermute p N s a)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] act p N a l (column p N (reciprocal p N s a) l j) ≐ unitVector p N j := by
  have hit := surjective p N a l (unitVector p N j) hp
    (regular_at _ _ _ _ _ hp h hl) (unit_lt _ _ _ hp)
  have e := solve_at (Γ := Γ) p N a l j
  have col := build_column solveBody p N s a l j hp hl hj (lt_congr e.eqSymm (.eqRefl _) hit.andE₁)
  exact (image_congr _ _ _ _ (col.eqTrans e)).eqTrans hit.andE₂

theorem right_inverse (p N s a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] allPermute p N s a) :
    Γ ⊢[PRAAx] product p N s a (reciprocal p N s a) ≐ identity p N s := by
  refine columns_ext _ _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn) (identity_lt _ _ _ hp hn) ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp,h] using
    [subst_column,subst_product,subst_reciprocal,subst_identity,subst_allPermute]
  exact (product_column _ _ _ _ _ _ _ hp hl hj).eqTrans
    ((solve_column _ _ _ _ _ _ hp h hl hj).eqTrans (identity_column _ _ _ _ _ hp hl hj).eqSymm)

theorem left_inverse (p N s a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a (volume p N s))
    (h : Γ ⊢[PRAAx] allPermute p N s a) :
    Γ ⊢[PRAAx] product p N s (reciprocal p N s a) a ≐ identity p N s := by
  refine cancel_left p N s a _ _ hp hn h (product_lt _ _ _ _ _ hp hn) (identity_lt _ _ _ hp hn) ?_
  refine (product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ (right_inverse _ _ _ _ hp hn h) (.eqRefl _)).eqTrans
    ((left_identity _ _ _ _ hp hn ha).eqTrans (right_identity _ _ _ _ hp hn ha).eqSymm)

#print axioms solve_column
#print axioms right_inverse
#print axioms left_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
