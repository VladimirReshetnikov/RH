import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPermutationEquality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueWave

/-! A family of q permutations that hits a test exactly once per
input proves that the test has density 1/q. For a nonzero linear
form one translates by scalar multiples of a vector sent to one. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueTiling

open_ipra
open SpreadResidueKernel (spike spike_at spike_sum coincidence balance count diagonal_balance)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open SpreadGramPermutation (reindex_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equation (F p s : PTm 2) (N t y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    eqb (inst2 s (var 0) (Syn.shift z)) (Syn.shift t) ≐
      inst2 F (inst2 p (var 0) (pairT (Syn.shift t) (Syn.shift z))) (Syn.shift y))

def tiling (F p inv s : PTm 2) (N q y z : PTm n) : Fm PTm n :=
  (.all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 s (var 0) (Syn.shift z)) (Syn.shift q))) ⋏
    .all (lt (var 0) (Syn.shift q) ⟶
      boundedLeftInverse p inv (Syn.shift N) (pairT (var 0) (Syn.shift z)) ⋏
      equation F p s (Syn.shift N) (var 0) (Syn.shift y) (Syn.shift z))

ipra_subst equation [Syn.subst_shift,Syn.shift_subst]
ipra_subst tiling [Syn.subst_shift,Syn.shift_subst]

private def table (s : PTm 2) : PTm 3 := eqb (inst2 s (var 1) (var 2)) (var 0)

private theorem table_at (s : PTm 2) (t i z : PTm n) :
    inst3 (table s) t i z = eqb (inst2 s i z) t := by
  change Syn.subst ![t,i,z] (table s) = _
  simp only [table,subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem row_eq (F p inv s : PTm 2) (N t y z : PTm n)
    (h : Γ ⊢[PRAAx] boundedLeftInverse p inv N (pairT t z) ⋏ equation F p s N t y z) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (table s))) N (pairT t z) ≐ ap2 (sumF F) N y := by
  refine reindex_eq _ F p inv _ _ _ _ h.andE₁ ?_
  ipra_enter [hi]
  rw [inst2_rowB,table_at]
  ipra_rw [fst_pair _ _,snd_pair _ _]
  exact h.andE₂.allOpen.wk.impE hi

theorem cardinality (F p inv s : PTm 2) (N q y z : PTm n)
    (h : Γ ⊢[PRAAx] tiling F p inv s N q y z) :
    Γ ⊢[PRAAx] q*ap2 (sumF F) N y ≐ N := by
  refine (sum_const_param _ _).eqSymm.eqTrans (Prf.eqTrans ?_
    ((fubini (table s) q N z).eqTrans (Prf.eqTrans ?_ (sum_one_body N zero))))
  · apply sum_congr_bounded
    ipra_enter [ht]
    have r := h.andE₂.allOpen.wk.impE ht
    refine Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm
    exact (row_eq F p inv s _ _ _ _ r).eqSymm
  · apply sum_congr_bounded
    ipra_enter [hi]
    have r := h.andE₁.allOpen.wk.impE hi
    rw [show ∀ (i y : PTm (n+1)), inst2 (one : PTm 2) i y = one by simp [inst2]]
    refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (spike_sum _ _ r))
    apply sum_congr_bounded
    ipra_enter [_ht]
    rw [inst2_colB,table_at,spike_at]
    ipra_rw [fst_pair _ _,snd_pair _ _]

theorem balance_of_tiling (D p inv s : PTm 2) (N q x y z : PTm n)
    (h : Γ ⊢[PRAAx] neg (y ≐ x) ⟶ tiling (coincidence D) p inv s N q (pairT x y) z) :
    Γ ⊢[PRAAx] balance D N q x y := by
  refine .orE (eq_or_ne y x) ?_ ?_
  · have e : (y ≐ x) :: Γ ⊢[PRAAx] y ≐ x := .hyp0
    ipra_rw [e] using [SpreadResidueKernel.subst_balance]
    exact diagonal_balance _ _ _ _
  · have e : neg (y ≐ x) :: Γ ⊢[PRAAx] neg (y ≐ x) := .hyp0
    have c := cardinality _ _ _ _ _ _ _ _ (h.wk.impE e)
    unfold balance count
    ipra_rw [c,eqb_of_ne e]
    ipra_ring

#print axioms balance_of_tiling
#print axioms cardinality

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueTiling
