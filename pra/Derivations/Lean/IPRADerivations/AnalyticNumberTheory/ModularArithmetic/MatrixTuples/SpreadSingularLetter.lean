import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPack

/-! At position l use the compressed matrix and at every
other position keep the original matrix. Both encodings use
the same radix, including for indices outside the input list. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def letter (A : PTm 3) (v : PTm 2) (p m x l t a j : PTm n) :=
  sel (eqb l j) (packed A v p m (pairT j x) t a)
    (rectangle A p (succ m) (succ m) (pairT j x))

ipra_subst letter [sel]

theorem special (A : PTm 3) (v : PTm 2) (p m x l t a : PTm n) :
    Γ ⊢[PRAAx] letter A v p m x l t a l ≐ packed A v p m (pairT l x) t a :=
  sel_one (eqb_of_eq (.eqRefl l))

theorem ordinary (A : PTm 3) (v : PTm 2) (p m x l t a j : PTm n) (h : Γ ⊢[PRAAx] neg (l ≐ j)) :
    Γ ⊢[PRAAx] letter A v p m x l t a j ≐ rectangle A p (succ m) (succ m) (pairT j x) :=
  sel_zero (eqb_of_ne h)

theorem letter_lt (A : PTm 3) (v : PTm 2) (p m x l t a j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] lt (letter A v p m x l t a j) (base p (succ m)) := by
  ipra_cases (eq_or_ne l j) as [here,other] with [hp]
  · ipra_rw [← here,special] using [subst_letter,subst_packed]
    exact packed_lt _ _ _ _ _ _ _ hp
  · exact lt_congr (ordinary _ _ _ _ _ _ _ _ _ other).eqSymm (.eqRefl _) (below _ _ _ _ hp)

theorem square_same (A : PTm 3) (p N x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] rectangle A p N N x ≐ rectangle A p N N y) :
    Γ ⊢[PRAAx] sameMatrix A p N x y := by
  unfold sameMatrix equalMod
  ipra_enter [hi,hj] with [hp,e] using [subst_rectangle]
  ipra_rw [row_at,row_at] using [subst_inst2,subst_inst3]
  exact cell_at _ _ _ _ _ _ _ _ hp hi hj e

theorem base_large (p m : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (base p (succ m)) := by
  have a := Common.one_le_succ (Γ := Γ) m
  have b := Common.one_le_mul _ _ a a
  unfold base
  ipra_rw [Common.pos_of_one_le b,pw_succ]
  exact le_trans hp (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp) _)))

#print axioms letter_lt
#print axioms square_same
#print axioms base_large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
