import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularMatrixGroup
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalBlockDifference
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifference

/-! # Operators with a kernel depending on relative position

The row and column spaces may have different numbers of copies.
Their simultaneous translation leaves the table unchanged. For
a square table this gives an endomorphism commuting with the action. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalPermutationSum (copies copies_at copies_permutes copies_compose permutes)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq subst_matEq matMul subst_matMul)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks permutation_compose)
open RationalIndependentColumns (isometries)

variable {q p d f g h : PTm n}
open RationalPermutationSum (key subst_key copies_key)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalPermutationMatrix (invariantRect invariantRectRow intertwines)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (permutation_difference)

variable {i j m k : PTm n}

private def body (K : PTm 2) : PTm 3 :=
  let N := fstT (var 2)
  let u := fstT (sndT (var 2))
  let z := sndT (sndT (var 2))
  inst2 K (key (permutation true) N u (var 0) (var 1)) z

def kernel (K : PTm 2) (m k N u z : PTm n) :=
  table (body K) (m*N) (k*N) (pairT N (pairT u z))

ipra_subst kernel [subst_table]

theorem kernel_at (K : PTm 2) (u z : PTm n) {N : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (m*N)) (hj : Γ ⊢[PRAAx] lt j (k*N)) :
    Γ ⊢[PRAAx] cell (kernel K m k N u z) i j ≐ inst2 K (key (permutation true) N u i j) z := by
  refine (table_lookup (body K) _ _ _ _ _ hi hj).eqTrans ?_
  simp only [body,subst_inst2,subst_key,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst2,subst_key]

theorem fixed_key (i j : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let shift := fun x => inst2 (copies (permutation true)) x (pairT N (pairT g u))
    Γ ⊢[PRAAx] key (permutation true) N u (shift i) (shift j) ≐ key (permutation true) N u i j := by
  have pos := total_pos d f hq hp
  have hn := Common.pos_of_one_le pos
  exact copies_key pos (permutes_ranks hq hp hg).andE₂.andE₁
    (permutation_difference true hq hp hg (div_mod_at hn).andE₂ (div_mod_at hn).andE₂)

theorem inverse_copies (m : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] permutes (copies (permutation true)) (copies (permutation false)) (m*N)
      (pairT N (pairT g (args q p d f))) := by
  have both := copies_permutes m (total_pos _ _ hq hp) (permutes_ranks hq hp hg)
  exact .andI both.andE₂.andE₁ (.andI both.andE₁ (.andI both.andE₂.andE₂.andE₂ both.andE₂.andE₂.andE₁))

theorem kernel_invariant (K : PTm 2) (m k z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let w := pairT N (pairT g u)
    let shift := copies (permutation true)
    Γ ⊢[PRAAx] invariantRect shift shift (kernel K m k N u z) (m*N) (k*N) w w := by
  dsimp only [invariantRect,invariantRectRow]
  ipra_enter [hi,hj] with [hq,hp,hg] using [subst_rationalEq,subst_cell,subst_kernel,
    subst_inst2,subst_pairT,subst_total,subst_args]
  ipra_scope [i,j] sh Δ shifting [m,k]
  have left := (inverse_copies m' hq hp hg).andE₁
  have right := (inverse_copies k' hq hp hg).andE₁
  refine rationalEq_of_eq ((kernel_at K _ _ (range_at _ _ _ _ left hi)
    (range_at _ _ _ _ right hj)).eqTrans ?_)
  exact (congrInst2 K (fixed_key _ _ hq hp hg) (.eqRefl _)).eqTrans (kernel_at K _ _ hi hj).eqSymm

theorem preserves_kernel (K : PTm 2) (m d f z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] preserves (action (permutation true)) (kernel K m m N u z) N (m*N) (data m N u) := by
  dsimp only [preserves]
  ipra_enter [hg] with [hq,hp] using [subst_matEq,subst_matMul,subst_inst2,subst_kernel,
    subst_data,subst_total,subst_args]
  ipra_rw [eval_action] using [subst_matEq,subst_matMul]
  have perm := inverse_copies (Syn.shift m) hq hp hg
  exact RationalMatrixAlgebra.matEq_symm (intertwines perm perm (kernel_invariant K _ _ _ hq hp hg))

#print axioms kernel_at
#print axioms fixed_key
#print axioms preserves_kernel

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
