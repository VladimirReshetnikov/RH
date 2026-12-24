import IPRADerivations.Core.Fubini
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.GeneratedModels.MaximumAttained

/-! # Attaining the maximum entry of a nonempty rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open RangeMaximum (mx mxF subst_mx le_mx)

private def rowMaximum (A : PTm 3) : PTm 2 :=
  mx (rowB A) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem rowMaximum_at {n : ℕ} {Γ : List (Fm PTm n)} (A : PTm 3) (i q y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMaximum A) i (pairT q y) ≐ mx (rowB A) q (pairT i y) := by
  simp only [inst2,rowMaximum,subst_mx,subst_fstT,subst_pairT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]
  exact congrAp2 (mxF (rowB A)) (fst_pair q y) (congrPairT (.eqRefl i) (snd_pair q y))

theorem box_maximum {M : PRAModel} {x : M.V} (A : PTm 3) (y : PTm 1) {n q : PTm 1}
    (hn : le one n ∈ theory M x) (hq : le one q ∈ theory M x) :
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
        le (inst3 A k l y) (inst3 A i j y) ∈ theory M x := by
  obtain ⟨i,hi,ei⟩ := maximum_attained (rowMaximum A) (pairT q y) hn
  obtain ⟨j,hj,ej⟩ := maximum_attained (rowB A) (pairT i y) hq
  refine ⟨i,j,hi,hj,?_⟩
  intro k l hk hl
  ipra_derive [hk,hl,ei,ej]
  refine le_trans (le_congr (Fubini.row_pt A k l y) (rowMaximum_at A k q y).eqSymm
    (le_mx (rowB A) hl)) ?_
  exact le_congr (.eqRefl _) (ipra_chain [← ei,rowMaximum_at A i q y,← ej,Fubini.row_pt A i j y])
    (le_mx (rowMaximum A) hk)

#print axioms box_maximum

end LeanProofs.IPRA.Foundations.GeneratedModels
