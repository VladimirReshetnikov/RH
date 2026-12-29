import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationTrace

/-! # The shifted diagonal sums of a regular action

Store one sum per group element. The number of regular copies and the
ambient matrix are free arithmetic parameters, so the same column can
be used under a binder without choosing a basis of a subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalMatrixAverages (traceColumn subst_traceColumn)
open RationalPermutationMatrix (shiftedDiagonal)
open RationalPermutationSum (copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g : PTm n}

private def shiftedColumnBody : PTm 3 :=
  let X := fstT (var 2)
  let m := fstT (sndT (var 2))
  let N := fstT (sndT (sndT (var 2)))
  let w := sndT (sndT (sndT (var 2)))
  sum (shiftedDiagonal (copies (permutation true))) m (pairT X (pairT N (pairT (var 0) w)))

def shiftedColumn (q p d f a X : PTm n) : PTm n :=
  let N := total q p d f
  table shiftedColumnBody N one (pairT X (pairT (a*N) (pairT N (args q p d f))))

ipra_subst shiftedColumn [subst_table,subst_total,subst_args]

theorem shiftedColumn_at (a X : PTm n) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] cell (shiftedColumn q p d f a X) g zero ≐
      sum (shiftedDiagonal (copies (permutation true))) (a*N)
        (pairT X (pairT N (pairT g (args q p d f)))) := by
  ipra_table hg (le_refl one) [shiftedColumnBody,subst_sum]

theorem traceColumn_eq_shifted (d f a X : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (traceColumn Span.columnActions N X (a*N) (data a N (args q p d f)))
      (shiftedColumn q p d f a X) N one := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hg,hj] with [hq,hp] using [subst_rationalEq,subst_cell,subst_traceColumn,
    subst_data,subst_total,subst_args,subst_shiftedColumn]
  ipra_scope [g,j] sh Δ shifting [a,X]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((traceColumn_shifted a' X' hq hp hg).eqTrans (shiftedColumn_at a' X' hg).eqSymm)

theorem Span.traceColumn_eq_shifted (a : Span n) (X : PTm n) (hq : Γ ⊢[PRAAx] le two a.q)
    (hp : Γ ⊢[PRAAx] le two a.p) :
    Γ ⊢[PRAAx] matEq (traceColumn Span.columnActions a.N X a.rows a.columnActionCode)
      (shiftedColumn a.q a.p a.d a.f a.m X) a.N one :=
  Regular.traceColumn_eq_shifted a.d a.f a.m X hq hp

#print axioms shiftedColumn_at
#print axioms traceColumn_eq_shifted
#print axioms Span.traceColumn_eq_shifted

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
