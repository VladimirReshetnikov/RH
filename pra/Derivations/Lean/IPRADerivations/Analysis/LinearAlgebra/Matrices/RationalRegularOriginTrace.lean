import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockOriginTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # Diagonal traces on copies of the regular action

A commuting operator has constant diagonal on each orbit of the
row permutation. Translating the second coordinate to the unit gives
an explicit principal submatrix whose trace accounts for all rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total subst_args subst_total permutation relative_self total_pos)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra (cell_congr subst_matEq subst_matMul)
open RationalMatrixTraceAndProjectors (repeatedDiagonal repeatedBlock subst_repeatedBlock
  trace_at_origins matTrace originBlock)
open RationalPermutationMatrix (invariant_of_commutes invariant_at)
open RationalPermutationSum (copies_block)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q p d f m i g : PTm n}

theorem origin_diagonal (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] preserves (action (permutation true)) M (total q p d f)
      (m*total q p d f) (data m (total q p d f) (args q p d f)))
    (hi : Γ ⊢[PRAAx] lt i m) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] rationalEq (cell M (i*N) (i*N)) (cell M (i*N+g) (i*N+g)) := by
  have comm := preserves_at h hg
  ipra_rw [eval_action] at comm using [subst_matEq,subst_matMul]
  have inv := invariant_of_commutes (inverse_copies m hq hp hg) comm
  have idx := Order.mul_add_lt_mul hi hg
  have e := invariant_at inv idx idx
  have move := (copies_block (permutation true) i (pairT g (args q p d f))
    (total_pos d f hq hp) hg).eqTrans
    ((congrAdd (.eqRefl _) (relative_self hq hp hg)).eqTrans (add_zero _))
  exact rationalEq_congr (cell_congr (.eqRefl _) move move) (.eqRefl _) e

theorem regular_trace (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] preserves (action (permutation true)) M (total q p d f)
      (m*total q p d f) (data m (total q p d f) (args q p d f))) :
    let N := total q p d f
    Γ ⊢[PRAAx] matTrace M (m*N) ≐ multiply (matTrace (originBlock M m N) m) (natCode N) := by
  apply trace_at_origins
  unfold repeatedDiagonal
  ipra_enter [hi] with [hq,hp,h] using [subst_repeatedBlock,subst_preserves,subst_data,
    subst_total,subst_args]
  unfold repeatedBlock
  ipra_enter [hg] with [hq,hp,h,hi] using [subst_cell,subst_rationalEq,subst_total,subst_args,
    subst_data,subst_preserves]
  exact origin_diagonal hq hp h hi hg

#print axioms origin_diagonal
#print axioms regular_trace

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
