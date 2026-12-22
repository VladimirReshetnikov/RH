import IPRADerivations.Algebra.PolynomialWords.PowerGrid
import IPRADerivations.Combinatorics.StirlingPowers
import IPRADerivations.Core.Fubini

/-!
# Falling factorials as a basis for polynomial evaluation

In a list of `N` coefficients, the coefficient of `(z)_i` is the sum of
`f(j,x) S(j,i)` over `j < N`. Pad the power expansion to the common
length `N` and transpose the two sums. All terms are natural numbers.
-/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.NewtonGrid

open_ipra
open LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid (monomial monomial_value value)
open LeanProofs.IPRA.Combinatorics.Stirling (stir stir_above)
open LeanProofs.IPRA.Combinatorics.StirlingPowers (ff tB tB_at stirling_powers congrStir)
open LeanProofs.IPRA.Fubini (row_pt col_pt)
open LeanProofs.IPRA.Probability.Independence (shift_inst2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (f : PTm 2) : PTm 2 :=
  inst2 f (var 0) (sndT (var 1)) * stir (var 0) (fstT (var 1))

theorem column_at (f : PTm 2) (x i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (column f) j (pairT i x) ≐ inst2 f j x * stir j i := by
  have h : inst2 (column f) j (pairT i x) =
      inst2 f j (sndT (pairT i x)) * stir j (fstT (pairT i x)) := by
    change Syn.subst ![j, pairT i x] (column f) = _
    simp [column, stir]
  rw [h]
  exact congrMul (congrInst2 f (.eqRefl j) (snd_pair i x)) (congrStir (.eqRefl j) (fst_pair i x))

/-- The coefficient of `(z)_i` in the falling-factorial expansion. -/
def transform (f : PTm 2) : PTm 2 :=
  ap2 (sumF (column f)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem transform_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (transform f) i (pairT N x) ≐ ap2 (sumF (column f)) N (pairT i x) := by
  ipra_eval [transform]

def row (f : PTm 2) : PTm 2 :=
  inst2 (transform f) (var 0) (sndT (var 1)) * ff (fstT (var 1)) (var 0)

theorem row_at (f : PTm 2) (N x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (row f) i (pairT z (pairT N x)) ≐ inst2 (transform f) i (pairT N x) * ff z i := by
  ipra_eval! [row, ff, subst_inst2]
  exact congrMul (transform_at f N x i).eqSymm (.eqRefl _)

/-- The terms with `i > j` all contain `S(j,i) = 0`. -/
private theorem padded_power {j N : PTm n} (z : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ap2 (sumF tB) N (pairT j z) ≐ pw z j := by
  refine .eqTrans (SumTactics.sum_cut_at_bounded tB hj (.allImpI ?_)) (stirling_powers j z)
  rw [shift_pairT, shift_succ'']
  exact (tB_at _ _ _).eqTrans ((congrMul (stir_above (le_add_right _ _)) (.eqRefl _)).eqTrans
    (zero_mul _))

/-- Entry `(j,i)` of the double sum is `f(j,x) S(j,i) (z)_i`. -/
private def cell (f : PTm 2) : PTm 3 :=
  inst2 f (var 0) (sndT (var 2)) * inst2 tB (var 1) (pairT (var 0) (fstT (var 2)))

private theorem cell_at (f : PTm 2) (x z j i : PTm n) :
    Γ ⊢[PRAAx] inst3 (cell f) j i (pairT z x) ≐ inst2 f j x * inst2 tB i (pairT j z) := by
  ipra_eval! [cell, subst_inst2]
  exact congrMul (.eqRefl _) (tB_at i j z).eqSymm

private theorem expand (f : PTm 2) (N x z j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (oB (cell f)) j (pairT N (pairT z x)) ≐ inst2 (monomial f) j (pairT z x) := by
  refine (oB_at _ _ _ _).eqTrans (.eqTrans ?_ (monomial_value f x z j).eqSymm)
  refine .eqTrans ?_ (congrMul (.eqRefl _) (padded_power z hj))
  refine sum_scale_bounded _ _ _ _ _ _ (.allImpI ?_)
  simp only [shift_pairT, shift_inst2]
  exact (row_pt _ _ _ _).eqTrans (cell_at _ _ _ _ _)

private theorem collect (f : PTm 2) (N x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (cell f)) i (pairT N (pairT z x)) ≐ inst2 (row f) i (pairT z (pairT N x)) := by
  refine (pB_at _ _ _ _).eqTrans (.eqTrans ?_ (row_at f N x z i).eqSymm)
  refine .eqTrans ?_ (congrMul (transform_at f N x i).eqSymm (.eqRefl _))
  refine .eqTrans ?_ (mul_comm _ _)
  refine sum_scale_bounded _ _ _ _ _ _ (.allImpI ?_)
  simp only [shift_pairT, show Syn.shift (ff z i) = ff (Syn.shift z) (Syn.shift i) by simp [Syn.shift]]
  refine (col_pt _ _ _ _).eqTrans ((cell_at _ _ _ _ _).eqTrans ?_)
  refine (congrMul (.eqRefl _) (tB_at _ _ _)).eqTrans ?_
  exact (mul_assoc _ _ _).eqSymm.eqTrans ((mul_comm _ _).eqTrans
    (congrMul (.eqRefl _) (column_at _ _ _ _).eqSymm))

theorem change_basis (f : PTm 2) (N x z : PTm n) :
    Γ ⊢[PRAAx] value f N x z ≐ ap2 (sumF (row f)) N (pairT z (pairT N x)) := by
  refine .eqTrans ?_ ((fubini (cell f) N N (pairT z x)).eqTrans ?_)
  · refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
    simp only [shift_pairT]
    exact (expand f _ _ _ _ Prf.hyp0).eqSymm
  · refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
    simp only [shift_pairT]
    exact collect _ _ _ _ _

#print axioms change_basis

end LeanProofs.IPRA.Algebra.PolynomialWords.NewtonGrid
