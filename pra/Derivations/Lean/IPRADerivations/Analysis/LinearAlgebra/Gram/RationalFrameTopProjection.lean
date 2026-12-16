import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralAlternatives
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSharedColumns

/-! # Recovering the alternative for a pair from the individual frame conditions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_right matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k N R S A Y P Q E U V r j : PTm n}

def marked (k N R A Y P E U r j : PTm n) :=
  (neg (k ≐ N) ⟶ agreeTail (matMul R A r r r) U r r j) ⋏
    (k ≐ N ⟶ matEq P (matMul E Y r r r) r r ⋏ matEq (matMul E P r r r) P r r ⋏
      matEq (matMul (transpose E r r) R r r r) R r r)

ipra_subst marked [subst_agreeTail,subst_matMul,subst_matEq,subst_transpose]

theorem marked_pair (l : Γ ⊢[PRAAx] marked k N R A Y P E U r j)
    (right : Γ ⊢[PRAAx] marked k N S A Y Q E V r j) (eq : Γ ⊢[PRAAx] matEq U V r r) :
    Γ ⊢[PRAAx] sharedOrTop R S A Y P E r j := by
  unfold marked at l right
  unfold sharedOrTop
  ipra_rcases eq_or_ne k N as full | ne with [l,right,eq]
  · ipra_rcases l.andE₂.impE full as ⟨sel,proj,fix⟩
    have other := (right.andE₂.impE full).andE₂.andE₂
    exact .orI₂ (.andI sel (.andI proj (matEq_trans (matMul_sub_right _ R S r r r)
      (matSub_congr_matEq fix other))))
  exact .orI₁ (agree_tail_trans (l.andE₁.impE ne) (right.andE₁.impE ne) eq)

#print axioms marked_pair

end LeanProofs.IPRA.Analysis.RationalSplitColumn
