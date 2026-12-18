import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularComposition

/-! The list of surviving tuples is closed under multiplication.
The kernel proof itself needs only the two action laws. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_at (p N s w l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] allPermute p N s w) (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] regularAt p N w l := by
  refine regular_of_permutation _ _ _ _ hp ?_
  ipra_elim h at l with [hl] using [allPermute,subst_permutes]

theorem product_injective (p N s a b l u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] allPermute p N s a) (hb : Γ ⊢[PRAAx] allPermute p N s b)
    (hl : Γ ⊢[PRAAx] lt l s) (hu : Γ ⊢[PRAAx] lt u (pw p N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] act p N (product p N s a b) l u ≐ act p N (product p N s a b) l v) :
    Γ ⊢[PRAAx] u ≐ v := by
  have same := (composition p N s a b l u hp hl).eqSymm.eqTrans
    (e.eqTrans (composition p N s a b l v hp hl))
  refine injective p N b l u v hp (regular_at _ _ _ _ _ hp hb hl) hu hv ?_
  exact injective p N a l _ _ hp (regular_at _ _ _ _ _ hp ha hl)
    (act_lt _ _ _ _ _ hp) (act_lt _ _ _ _ _ hp) same

theorem closed (p N s a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] allPermute p N s a) (hb : Γ ⊢[PRAAx] allPermute p N s b) :
    Γ ⊢[PRAAx] allPermute p N s (product p N s a b) := by
  refine permute_all _ _ _ _ hp ?_
  unfold regular regularAt
  ipra_enter [hl,hu,h] with [hp,ha,hb] using [subst_allPermute,subst_product,subst_vanishes]
  exact product_injective _ _ _ _ _ _ _ _ hp ha hb hl hu
    (zero_lt_pw (le_trans Common.one_le_two hp) _) (kernel_image _ _ _ _ _ hp h)

theorem multiply (p N s a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] allPermute p N s a) (hb : Γ ⊢[PRAAx] allPermute p N s b) :
    let w := product p N s a b
    let i := index p N s w
    Γ ⊢[PRAAx] lt i (survivors p N s) ⋏ survivor p N s i ≐ w :=
  locate_tuple _ _ _ _ hp (product_lt _ _ _ _ _ hp hn) (closed _ _ _ _ _ hp ha hb)

#print axioms product_injective
#print axioms closed
#print axioms multiply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
