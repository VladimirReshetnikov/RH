import IPRADerivations.Algebra.FiniteSeries.Rectangle
import IPRADerivations.Algebra.FiniteSeries.TotalOrder

/-! # From a triangular truncation to a full product of graded series -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient at order i vanishes below degree a*i. -/
def gradedThrough (f : PTm 2) (q F N x a m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift N)
      (inst2 f (var 0) (Syn.shift x)) (Syn.shift a * var 0))
omit [Coefficients] in
ipra_subst gradedThrough [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_jetVanish]

private theorem product_row (g : PTm 2) (q F R S N A y a m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le N (a * succ m))
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hA : Γ ⊢[PRAAx] jetVanish q F N A (a*i))
    (hg : Γ ⊢[PRAAx] gradedThrough g q F N y a m) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetSum g q F N (succ m) y) ≐
      jetMul q F R S N A (inst2 (jetPrefixBody g) (monus m i) (jetPrefixData q F N y)) := by
  refine .eqTrans (jet_mul_sum_prefix g q F R S N A y (succ m) i hq ?_) ?_
  · unfold gradedThrough at hg
    ipra_enter [hj,cut] with [hA,hN] using [subst_jetVanish,subst_jetMul,subst_jetZero]
    ipra_scope j sh Δ shifting [a,i,m]
    have ht := le_trans (Common.le_add_monus (Γ := Δ) (succ m') i')
      (add_le_add₂ (le_refl _) cut)
    have hb := le_congr (.eqRefl _) (mul_add a' i' j) (le_trans hN (mul_le_mul_left a' ht))
    exact jet_vanish_zero_mul _ _ _ _ _ _ _ _ _ hA (hg.allOpen.wk2.impE hj) hb

  · refine jet_mul_congr _ _ _ _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_prefix_at _ _ _ _ _ _).eqSymm)
    ipra_rw [Common.monus_succ_of_le (Common.le_of_lt_succ hi)] using [subst_jetSum]

/-- At a sufficient outer cutoff all products above its last diagonal
vanish at every retained degree, so the sum is a full product. -/
theorem jet_triangle_product (f g : PTm 2) (q F R S N x y a m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hN : Γ ⊢[PRAAx] le N (a * succ m))
    (hf : Γ ⊢[PRAAx] gradedThrough f q F N x a m) (hg : Γ ⊢[PRAAx] gradedThrough g q F N y a m) :
    Γ ⊢[PRAAx] jetCauchy f (jetPrefixBody g) q F R S N x (jetPrefixData q F N y) m ≐
      jetMul q F R S N (jetSum f q F N (succ m) x) (jetSum g q F N (succ m) y) := by
  refine .eqSymm ((jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans
    (jet_sum_product _ _ _ _ _ _ _ _ _ _ _ hq ?_))
  unfold gradedThrough at hf
  ipra_enter [hi] with [hq,hF,hN,hg] using
    [subst_jetSum,subst_jetCrossData,subst_jetPrefixData,subst_gradedThrough]
  exact (jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans
    ((product_row _ _ _ _ _ _ _ _ _ _ _ hq hN hi (hf.allOpen.wk.impE hi) hg).eqTrans
      (jet_cross_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms jet_triangle_product

end LeanProofs.IPRA.Algebra.FiniteSeries
