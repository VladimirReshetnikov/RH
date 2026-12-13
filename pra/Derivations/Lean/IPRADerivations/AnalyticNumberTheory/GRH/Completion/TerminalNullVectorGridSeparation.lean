import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridNode

/-! A single adaptive node suffices. The bounded search only chooses where
to evaluate the two polynomials, and never assumes they have equal coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def node (f g : PTm 2) (p k N x y : PTm n) :=
  pw p (depth k N (succ (first f g p k N x y)))
ipra_subst node [subst_depth,subst_first]

theorem separate (f g : PTm 2) (p k N x y j : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx]
      rem (value f N x (node f g p k N x y)) (pw p (depth k N zero)) ≐
      rem (value g N y (node f g p k N x y)) (pw p (depth k N zero))) :
    Γ ⊢[PRAAx] rem (inst2 f j x) (pw p k) ≐ rem (inst2 g j y) (pw p k) := by
  have spec := Search.search_spec (Γ := Γ) (f := check f g) N j (data p k N x y)
  ipra_cases (lt_or_eq_of_le spec.andE₁) as [hi,done] with [spec,hp,hj,e]
  · have hit := spec.andE₂.andE₁.impE hi
    have ok := read_node f g p k N x y (first f g p k N x y) hp hi (.eqRefl _) e
    exact succ_ne_zero' _ (ok.eqSymm.eqTrans ((check_at _ _ _ _ _ _ _ _).eqSymm.eqTrans hit))
  · exact lower hp (depth_lower k N (succ j))
      (earlier f g p k N x y j (lt_congr (.eqRefl _) done.eqSymm hj))

#print axioms separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
