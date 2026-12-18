import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTuple

/-! The selected place can be any place with a normalized
kernel witness. Other singular matrices in the same tuple
are stored and compared just like invertible matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameTuple (A : PTm 3) (p N s x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    sameMatrix A (Syn.shift p) (Syn.shift N)
      (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)))

ipra_subst sameTuple [Syn.subst_shift,Syn.shift_subst]

theorem elsewhere (A : PTm 3) (v : PTm 2) (p m s x y l t u a b j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j s) (off : Γ ⊢[PRAAx] neg (l ≐ j))
    (e : Γ ⊢[PRAAx] tuple A v p m s x l t a ≐ tuple A v p m s y l u b) :
    Γ ⊢[PRAAx] sameMatrix A p (succ m) (pairT j x) (pairT j y) := by
  have h := same_letter A v p m s x y l t u a b j hp hj e
  exact square_same _ _ _ _ _ hp ((ordinary _ _ _ _ _ _ _ _ _ off).eqSymm.eqTrans
    (h.eqTrans (ordinary _ _ _ _ _ _ _ _ _ off)))

theorem unpack_tuple (A : PTm 3) (v : PTm 2) (p m s x y l t u a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] lt a (pred p)) (hb : Γ ⊢[PRAAx] lt b (pred p))
    (hx : Γ ⊢[PRAAx] witness A v p (succ m) (pairT l x) t)
    (hy : Γ ⊢[PRAAx] witness A v p (succ m) (pairT l y) u)
    (e : Γ ⊢[PRAAx] tuple A v p m s x l t a ≐ tuple A v p m s y l u b) :
    Γ ⊢[PRAAx] a ≐ b ⋏ sameTuple A p (succ m) s x y := by
  have h := same_letter A v p m s x y l t u a b l hp hl e
  have markedEq := (special _ _ _ _ _ _ _ _).eqSymm.eqTrans (h.eqTrans (special _ _ _ _ _ _ _ _))
  ipra_rcases unpack_matrix _ _ _ _ _ _ _ _ _ _ hp ha hb hx hy markedEq as ⟨digit,mat⟩
  refine .andI digit ?_
  unfold sameTuple
  ipra_enter [hj] with [hp,e,mat] using [subst_tuple,subst_sameMatrix]
  ipra_scope j sh Δ shifting [l]
  ipra_cases (eq_or_ne l' j) as [atSlot,off] with [hp,e,hj,mat]
  · ipra_rw [atSlot] at mat using [subst_sameMatrix]
    exact mat
  · exact elsewhere _ _ _ _ _ _ _ _ _ _ _ _ _ hp hj off e

#print axioms unpack_tuple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
