import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GeneratedModels.PrefixSelection

/-! # Extending a selected product by neutral rows

After the cutoff, the restricted numerator uses the same factors as
the denominator. Splitting both products at the cutoff preserves the ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open private enabled_iff from IPRADerivations.Foundations.GeneratedModels.PrefixSelection

def restrictTo (N : PTm 1) (W : PTm 2) : PTm 2 :=
  monus (succ (var 0)) (inst1 N (var 1)) + W

private theorem restrict_at {n : ℕ} (N : PTm 1) (W : PTm 2) (i y : PTm n) :
    inst2 (restrictTo N W) i y = monus (succ i) (inst1 N y) + inst2 W i y := by
  simp only [inst2,restrictTo,PTm.subst_add,PTm.subst_monus,PTm.subst_succ,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

variable {M : PRAModel} {x : M.V} {N J i : PTm 1} {W : PTm 2}

theorem restrict_iff :
    selected M x (restrictTo N W) i (var 0) ↔ lt i N ∈ theory M x ∧ selected M x W i (var 0) := by
  unfold selected
  rw [restrict_at,inst1_var]
  exact enabled_iff

private theorem tail_factor {n : ℕ} {Γ : List (Fm PTm n)} (g W : PTm 2) (N : PTm 1)
    (j y : PTm n) (late : Γ ⊢[PRAAx] le (inst1 N y) j) :
    Γ ⊢[PRAAx] inst2 (factor g (restrictTo N W)) j y ≐ inst2 (base g) j y := by
  have miss : Γ ⊢[PRAAx] neg (inst2 (restrictTo N W) j y ≐ zero) := by
    rw [restrict_at]
    exact .impI (le_lt_absurd _ late.wk (add_eq_zero_left Prf.hyp0))
  simp only [factor,inst2,PTm.subst_add,subst_eqb,PTm.subst_zero]
  exact (congrAdd (.eqRefl _) (eqb_of_ne miss)).eqTrans (add_zero _)

private theorem tail_product {Γ : List (Fm PTm 1)} (g W : PTm 2) (N T y : PTm 1) :
    Γ ⊢[PRAAx] ap2 (prodF (offB (factor g (restrictTo N W)))) T (pairT (inst1 N y) y) ≐
      ap2 (prodF (offB (base g))) T (pairT (inst1 N y) y) := by
  ipra_prod_congr [_hi] using [subst_pairT,subst_inst1]
  refine (inst2_offB_pair _ _ _ _).eqTrans (.eqTrans ?_ (inst2_offB_pair _ _ _ _).eqSymm)
  exact tail_factor g W N _ _ (le_add_right _ _)

theorem weight_restrict (g W : PTm 2) (cut : le N J ∈ theory M x) :
    (weight g (restrictTo N W) J (var 0) * denominator g N (var 0) ≐
      weight g W N (var 0) * denominator g J (var 0)) ∈ theory M x := by
  have front : (weight g (restrictTo N W) N (var 0) ≐ weight g W N (var 0)) ∈ theory M x := by
    have a := weight_le (D := M) (x := x) (N := N) (F := restrictTo N W) (G := W)
      (z := var 0) g (fun _ _ h => (restrict_iff.mp h).2)
    have b := weight_le (D := M) (x := x) (N := N) (F := W) (G := restrictTo N W)
      (z := var 0) g (fun _ hi h => restrict_iff.mpr ⟨hi,h⟩)
    exact ipra_fact [a,b] => le_antisymm a b
  have back := GeneratedModels.of_derivation (M := M) (x := x) .nil
    (tail_product g W N (monus J N) (var 0))
  rw [inst1_var] at back
  ipra_derive [cut,front,back]
  unfold weight at front
  unfold weight denominator
  ipra_rw [prod_split_of_le (factor g (restrictTo N W)) cut,prod_split_of_le (base g) cut,front,back]
  ipra_ring

#print axioms restrict_iff
#print axioms weight_restrict

end LeanProofs.IPRA.Foundations.WeightedSelection
