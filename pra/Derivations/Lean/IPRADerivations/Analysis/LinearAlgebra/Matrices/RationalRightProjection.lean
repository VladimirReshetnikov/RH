import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRightKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifferenceChain

/-! # Symmetry and idempotency of a right invariant kernel

The intermediate row t in the square of the kernel is changed to
x = i t⁻¹. The two reads then give c(x) and c((j i⁻¹)x). -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_relative restoreIndex relativeIndex rightDifference
    subst_rightDifference
    rightDifference_lt rightDifference_inverse rightDifference_chain)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision (rationalEq_refl rationalEq_of_eq multiply_rationalEq_congr)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matMul matMul_cell matEq matEqRow subst_matMul)
open RationalPermutationSum (sum_eq reindexes)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalSignedPairing (dot dotBody dot_at subst_dot moved moved_at)
open RationalSymmetricFactorization (symmetric symmetricRow symmetric_at subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f N u z i j g h : PTm n} {c : PTm 2}

def inverseRow (c : PTm 2) (N u z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 (permutation false) (var 0) (pairT (Syn.shift g) (Syn.shift u)) ≐ zero ⟶
    rationalEq (inst2 c (Syn.shift g) (Syn.shift z)) (inst2 c (var 0) (Syn.shift z)))

def inverseValues (c : PTm 2) (N u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inverseRow c (Syn.shift N) (Syn.shift u) (Syn.shift z) (var 0))

ipra_subst inverseRow [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_rationalEq]
ipra_subst inverseValues [Syn.shift_subst,Syn.subst_shift,subst_inverseRow]

theorem inverseValues_at (a : Γ ⊢[PRAAx] inverseValues c N u z)
    (hg : Γ ⊢[PRAAx] lt g N) (hh : Γ ⊢[PRAAx] lt h N)
    (e : Γ ⊢[PRAAx] inst2 (permutation false) h (pairT g u) ≐ zero) :
    Γ ⊢[PRAAx] rationalEq (inst2 c g z) (inst2 c h z) := by
  have b : Γ ⊢[PRAAx] inverseRow c N u z g := by
    ipra_elim a at g with [hg] using [inverseValues,subst_inverseRow]
  ipra_elim b at h with [hh,e] using [inverseRow,subst_inst2,subst_rationalEq]

theorem rightKernel_symmetric (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] inverseValues c (total q p d f) (args q p d f) z) :
    Γ ⊢[PRAAx] symmetric (rightKernel c (total q p d f) (args q p d f) z) (total q p d f) := by
  unfold symmetric symmetricRow
  ipra_enter [hi,hj] with [hq,hp,a] using [subst_rightKernel,subst_total,subst_args,
    subst_inverseValues,subst_rationalEq,subst_cell]
  exact rationalEq_congr (rightKernel_at _ _ _ hi hj).eqSymm (rightKernel_at _ _ _ hj hi).eqSymm
    (inverseValues_at a (rightDifference_lt hq hp hi hj) (rightDifference_lt hq hp hj hi)
      (rightDifference_inverse hq hp hi hj))

def normalDot (c : PTm 2) (N u z g : PTm n) :=
  dot c (moved (permutation false) c) N z (pairT (pairT g u) z)

def reproduces (c : PTm 2) (N u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (normalDot c (Syn.shift N) (Syn.shift u) (Syn.shift z) (var 0))
      (inst2 c (var 0) (Syn.shift z)))

ipra_subst normalDot [subst_dot]
ipra_subst reproduces [Syn.shift_subst,Syn.subst_shift,subst_normalDot,subst_inst2,subst_rationalEq]

theorem reproduces_at (h : Γ ⊢[PRAAx] reproduces c N u z) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] rationalEq (normalDot c N u z g) (inst2 c g z) := by
  ipra_elim h at g with [hg] using [reproduces,subst_normalDot,subst_inst2,subst_rationalEq]

theorem rightKernel_square (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] symmetric (rightKernel c (total q p d f) (args q p d f) z) (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let K := rightKernel c N u z
    Γ ⊢[PRAAx] normalDot c N u z (rightDifference i j u) ≐ cell (matMul K K N N N) i j := by
  dsimp only
  refine Prf.eqTrans ?_ (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm
  have perm := permutes_relative hq hp hi
  apply sum_eq (p := restoreIndex)
    (q := relativeIndex)
    (.andI perm.andE₂.andE₁ (.andI perm.andE₁ (.andI perm.andE₂.andE₂.andE₂ perm.andE₂.andE₂.andE₁)))
  unfold reindexes
  ipra_enter [ht] with [hq,hp,a,hi,hj] using [subst_total,subst_args,subst_inst2,subst_symmetric,
    subst_rightDifference,subst_rightKernel,subst_columnData,subst_entry]
  refine (dot_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_body_at _ _ _ _).eqSymm)
  ipra_scope t sh Δ shifting [q,p,d,f,z]
  let v := args q' p' d' f'
  have e := congrInst2 c (rightDifference_chain hq hp ht hi hj) (.eqRefl z')
  refine (multiply_congr (rightKernel_at c v z' ht hi).eqSymm
    ((moved_at _ _ _ _ _).eqTrans (e.eqTrans (rightKernel_at c v z' ht hj).eqSymm))).eqTrans ?_
  exact multiply_rationalEq_congr (symmetric_at a ht hi) (rationalEq_refl _)

theorem rightKernel_idempotent (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] symmetric (rightKernel c (total q p d f) (args q p d f) z) (total q p d f))
    (h : Γ ⊢[PRAAx] reproduces c (total q p d f) (args q p d f) z) :
    Γ ⊢[PRAAx] idempotent (rightKernel c (total q p d f) (args q p d f) z) (total q p d f) := by
  unfold idempotent matEq matEqRow
  ipra_enter [hi,hj] with [hq,hp,a,h] using [subst_rightKernel,subst_total,subst_args,
    subst_symmetric,subst_reproduces,subst_rationalEq,subst_cell,subst_matMul]
  exact rationalEq_congr (rightKernel_square hq hp a hi hj) (rightKernel_at _ _ _ hi hj).eqSymm
    (reproduces_at h (rightDifference_lt hq hp hi hj))

#print axioms rightKernel_symmetric
#print axioms rightKernel_square
#print axioms rightKernel_idempotent

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
