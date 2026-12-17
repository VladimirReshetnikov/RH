import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel
import IPRADerivations.Core.SpecializeTactic

/-! # Reading regular coefficients along translated diagonals

The coefficient at g is the entry of M at (g⁻¹ t, t), independently
of the argument t. In the single copy of the regular action these
entries constitute the diagonal of the translated matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalMatrixAlgebra (matMul subst_matMul cell_congr)
open RationalPermutationSum (copies copies_block)
open RationalDivision (rationalEq_of_eq rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {q p d f M N g t u w : PTm n}

def coefficientRow (c : PTm 2) (M N u w g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (cell (Syn.shift M) (inst2 (permutation true) (var 0)
      (pairT (Syn.shift g) (Syn.shift u))) (var 0)) (inst2 c (Syn.shift g) (Syn.shift w)))

def coefficientLaw (c : PTm 2) (M N u w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    coefficientRow c (Syn.shift M) (Syn.shift N) (Syn.shift u) (Syn.shift w) (var 0))

ipra_subst coefficientRow [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_inst2]
ipra_subst coefficientLaw [Syn.shift_subst,Syn.subst_shift,subst_coefficientRow]

theorem coefficient_at (law : Γ ⊢[PRAAx] coefficientLaw c M N u w)
    (hg : Γ ⊢[PRAAx] lt g N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] rationalEq (cell M (inst2 (permutation true) t (pairT g u)) t) (inst2 c g w) := by
  ipra_specialize law at g as row with [hg] using [coefficientLaw,subst_coefficientRow]
  ipra_elim row at t with [ht] using [coefficientRow,subst_rationalEq,subst_cell,subst_inst2]


theorem first_copy (a : PTm 2) (z : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] inst2 (copies a) t (pairT N z) ≐ inst2 a t z := by
  have drop (v : PTm n) : Γ ⊢[PRAAx] zero*N + v ≐ v :=
    (congrAdd (zero_mul _) (.eqRefl _)).eqTrans (zero_add _)
  exact (congrInst2 (copies a) (drop t).eqSymm (.eqRefl _)).eqTrans
    ((copies_block a zero z pos ht).eqTrans (drop _))

theorem translated_diagonal (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (law : Γ ⊢[PRAAx] coefficientLaw c M (total q p d f) (args q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (ht : Γ ⊢[PRAAx] lt t (one*total q p d f)) :
    let N := total q p d f
    let D := inst2 (action (permutation true)) g (data one N (args q p d f))
    Γ ⊢[PRAAx] rationalEq (cell (matMul D M (one*N) (one*N) (one*N)) t t) (inst2 c g w) := by
  intro N D
  have bound := lt_congr (.eqRefl _) (one_mul _) ht
  have shift := first_copy (permutation true) (pairT g (args q p d f)) (total_pos _ _ hq hp) bound
  dsimp only [D]
  ipra_rw [eval_action] using [subst_rationalEq,subst_cell,subst_matMul]
  exact rationalEq_trans (RationalPermutationMatrix.mul_at M (inverse_copies one hq hp hg).andE₁ ht ht)
    (rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) shift (.eqRefl _)))
      (coefficient_at law hg bound))

#print axioms translated_diagonal

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
