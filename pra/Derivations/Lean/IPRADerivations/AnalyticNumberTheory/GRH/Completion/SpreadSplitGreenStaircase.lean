import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldPrime

/-! The factor from the value of the identity class is the
product of p^i for i < N. Squaring that product and adjoining
the N diagonal digits recovers the ambient matrix volume. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powers : PTm 2 := pw (var 1) (var 0)
def staircase (p N : PTm n) := ap2 (prodF powers) N p
ipra_subst staircase [subst_ap2]

theorem stair_succ (p N : PTm n) :
    Γ ⊢[PRAAx] staircase p (succ N) ≐ staircase p N * pw p N := by
  simpa only [staircase,powers,pw,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using prod_succ (Γ := Γ) powers N p

private theorem next_square (p N : PTm n)
    (ih : Γ ⊢[PRAAx] le one (staircase p N) ⋏
      staircase p N * staircase p N * pw p N ≐ pw p (N*N)) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (staircase p (succ N)) ⋏
      staircase p (succ N) * staircase p (succ N) * pw p (succ N) ≐ pw p (succ N*succ N) := by
  ipra_rw [stair_succ]
  refine .andI (Common.one_le_mul _ _ ih.andE₁ (pw_one_le hp _)) ?_
  refine Prf.eqTrans ?_ ((congrMul ih.andE₂ (.eqRefl (pw p N * pw p (succ N)))).eqTrans ?_)
  · ipra_ring
  · ipra_pow_eq

theorem square (p N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (staircase p N) ⋏
      staircase p N * staircase p N * pw p N ≐ pw p (N*N) := by
  ipra_induct N (⟨trivial,trivial⟩) using [subst_staircase]
  · unfold staircase
    ipra_rw* [prod_zero,zero_mul,pw_zero,one_mul]
    exact .andI (le_refl _) (.eqRefl _)
  · ipra_step [ih] with [hp] using [subst_staircase]
    exact next_square _ _ ih hp

theorem matrix_volume (p r k s : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let N := dimension r k
    let V := pw (staircase p N) s
    Γ ⊢[PRAAx] V*V*pw (pw p N) s ≐ matrices p r k s := by
  intro N V
  have e := congrAp2 powF (.eqRefl s) (square p N hp).andE₂
  ipra_rw* [pw_mul_bases] at e
  exact e

#print axioms stair_succ
#print axioms square
#print axioms matrix_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
