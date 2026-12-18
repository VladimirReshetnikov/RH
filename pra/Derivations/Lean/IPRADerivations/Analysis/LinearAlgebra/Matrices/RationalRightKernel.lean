import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankRightDifference

/-! # Right invariant matrices on matrix tuple ranks

The kernel with coefficient c has entries c(y x⁻¹). Its translates
have constant diagonals. Invariance of c under conjugation by a
single group element is enough for the kernel to commute with that
element's action. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks conjugation
   rightDifference subst_rightDifference rightDifference_lt rightDifference_recover rightDifference_translate)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalPermutationSum (range_at)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalArithmetic (multiply)
open RationalCyclicAction (commutes)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (constantDiagonal trace_constant matTrace)
open RationalPermutationMatrix (matrix subst_matrix mul_at invariant invariantRow commutes_of_invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g N i j z u : PTm n} {c : PTm 2}

private def body (c : PTm 2) : PTm 3 :=
  inst2 c (rightDifference (var 0) (var 1) (fstT (var 2))) (sndT (var 2))

def rightKernel (c : PTm 2) (N u z : PTm n) := table (body c) N N (pairT u z)

ipra_subst rightKernel [subst_table]

theorem rightKernel_at (c : PTm 2) (u z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightKernel c N u z) i j ≐ inst2 c (rightDifference i j u) z := by
  refine (table_lookup (body c) _ _ _ _ _ hi hj).eqTrans ?_
  simp only [body,subst_inst2,subst_rightDifference,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change Γ ⊢[PRAAx] inst2 c (rightDifference i j (fstT (pairT u z))) (sndT (pairT u z)) ≐ _
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_rightDifference]

theorem rightKernel_diagonal (c : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] constantDiagonal (matMul (matrix (permutation true) N (pairT g u))
      (rightKernel c N u z) N N N) N (inst2 c g z) := by
  dsimp only [constantDiagonal]
  ipra_enter [hi] with [hq,hp,hg] using [subst_total,subst_args,subst_rationalEq,subst_cell,
    subst_matMul,subst_matrix,subst_rightKernel,subst_inst2]
  have h := (permutes_ranks hq hp hg).andE₂.andE₁
  refine rationalEq_trans (mul_at _ h hi hi) (rationalEq_of_eq ?_)
  exact (rightKernel_at _ _ _ (range_at _ _ _ _ h hi) hi).eqTrans
    (congrInst2 _ (rightDifference_recover hq hp hg hi) (.eqRefl _))

theorem rightKernel_trace (c : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] matTrace (matMul (matrix (permutation true) N (pairT g u))
      (rightKernel c N u z) N N N) N ≐ multiply (natCode N) (inst2 c g z) :=
  trace_constant (rightKernel_diagonal c z hq hp hg)

def conjugateAt (c : PTm 2) (N u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (inst2 c (inst2 conjugation (var 0) (pairT (Syn.shift g) (Syn.shift u))) (Syn.shift z))
      (inst2 c (var 0) (Syn.shift z)))

ipra_subst conjugateAt [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2]

theorem conjugateAt_read (h : Γ ⊢[PRAAx] conjugateAt c N u z g) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 c (inst2 conjugation i (pairT g u)) z) (inst2 c i z) := by
  ipra_elim h at i with [hi] using [conjugateAt,subst_inst2,subst_rationalEq]

theorem rightKernel_commutes (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (h : Γ ⊢[PRAAx] conjugateAt c (total q p d f) (args q p d f) z g) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] commutes (rightKernel c N u z) (matrix (permutation true) N (pairT g u)) N := by
  intro N u
  have perm := permutes_ranks hq hp hg
  apply commutes_of_invariant (q := permutation false)
    (.andI perm.andE₂.andE₁ (.andI perm.andE₁
      (.andI perm.andE₂.andE₂.andE₂ perm.andE₂.andE₂.andE₁)))
  unfold N u invariant invariantRow
  ipra_enter [hi,hj] with [hq,hp,hg,h] using [subst_total,subst_args,subst_conjugateAt,
    subst_rationalEq,subst_cell,subst_rightKernel,subst_inst2]
  have range := (permutes_ranks hq hp hg).andE₂.andE₁
  have step := conjugateAt_read h (rightDifference_lt hq hp hi hj)
  refine rationalEq_congr (Prf.eqSymm ?_) (Prf.eqSymm ?_) step
  · exact (rightKernel_at c _ _ (range_at _ _ _ _ range hi) (range_at _ _ _ _ range hj)).eqTrans
      (congrInst2 _ (rightDifference_translate hq hp hg hi hj) (.eqRefl _))
  exact rightKernel_at c _ _ hi hj

#print axioms rightKernel_trace
#print axioms rightKernel_commutes

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
