import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralConvolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNormalIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorRow
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # Projection tests on one copy of the regular representation

The row at the identity recovers the coefficients. Consequently kernel
equality detects equality of coefficients and kernel idempotence is
equivalent to the convolution equation. Transposition inverts the
coefficient argument, so a central kernel is normal. If it is also
idempotent, symmetry and inversion invariance follow. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks zero_product
    relative_self permutation_difference)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (commutes commute_congr)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalFiniteSum (termwiseEq term subst_termwiseEq)
open RationalIndependentColumns (idempotent symmetric_of_normal_idempotent)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c e : PTm 2} {q p d f w z i : PTm n}

theorem kernel_origin (c : PTm 2) (w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] cell (centralKernel c (total q p d f) (args q p d f) w) zero i ≐ inst2 c i w := by
  have pos := total_pos d f hq hp
  have undo := inverse_at _ _ _ _ _ (permutes_ranks hq hp pos).andE₂.andE₂.andE₁ hi
  have e := (congrInst2 (permutation true) (zero_product hq hp hi).eqSymm
    (.eqRefl (pairT zero (args q p d f)))).eqTrans undo
  exact (centralKernel_at c _ _ pos hi).eqTrans (congrInst2 c e (.eqRefl _))

theorem kernel_row (c : PTm 2) (d f w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] isRow c (centralKernel c N (args q p d f) w) N zero w := by
  dsimp only [isRow]
  ipra_enter [hi] with [hq,hp] using [subst_total,subst_args,subst_rationalEq,subst_cell,
    subst_centralKernel,subst_inst2]
  exact rationalEq_of_eq (kernel_origin c _ hq hp hi).eqSymm

theorem kernel_ext (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] termwiseEq c e (total q p d f) w z) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] matEq (centralKernel c N u w) (centralKernel e N u z) N N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp,h] using [subst_total,subst_args,subst_cell,subst_centralKernel,
    subst_termwiseEq,subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq (centralKernel_at c _ _ hi hj))
    (rationalEq_trans ?_ (rationalEq_of_eq (centralKernel_at e _ _ hi hj).eqSymm))
  have bound := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hj
  ipra_scope [a,b] sh Δ shifting [q,p,d,f]
  ipra_specialize h at (inst2 (permutation true) b (pairT a (args q' p' d' f'))) as result with [bound]
    using [termwiseEq,term,subst_rationalEq,subst_inst2]
  exact result

theorem kernel_faithful (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] matEq (centralKernel c (total q p d f) (args q p d f) w)
      (centralKernel e (total q p d f) (args q p d f) z) (total q p d f) (total q p d f)) :
    Γ ⊢[PRAAx] termwiseEq c e (total q p d f) w z := by
  unfold termwiseEq term
  ipra_enter [hi] with [hq,hp,h] using [subst_matEq,subst_total,subst_args,subst_centralKernel,
    subst_rationalEq,subst_inst2]
  exact rationalEq_trans (rationalEq_of_eq (kernel_origin c _ hq hp hi).eqSymm)
    (rationalEq_trans (matEq_at h (total_pos _ _ hq hp) hi) (rationalEq_of_eq (kernel_origin e _ hq hp hi)))

def convolutionIdempotent (c : PTm 2) (N u w : PTm n) :=
  termwiseEq (convolution (permutation true) c c) c N (convolutionData N u w w) w

ipra_subst convolutionIdempotent [subst_convolutionData,subst_termwiseEq]

theorem kernel_idempotent (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] convolutionIdempotent c (total q p d f) (args q p d f) w) :
    Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f) :=
  matEq_trans (kernel_product c c d f w w hq hp) (kernel_ext hq hp h)

theorem kernel_idempotent_iff (c : PTm 2) (d f w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] Fm.iff (idempotent (centralKernel c N u w) N) (convolutionIdempotent c N u w) :=
  .andI (.impI (kernel_faithful hq.wk hp.wk (matEq_trans
    (matEq_symm (kernel_product c c d f w w hq.wk hp.wk)) Prf.hyp0)))
    (.impI (kernel_idempotent hq.wk hp.wk Prf.hyp0))

def inverted (c : PTm 2) : PTm 2 :=
  inst2 c (inst2 (permutation true) zero (pairT (var 0) (fstT (var 1)))) (sndT (var 1))

def inversionInvariant (c : PTm 2) (N u w : PTm n) := termwiseEq (inverted c) c N (pairT u w) w

ipra_subst inversionInvariant [subst_termwiseEq]

theorem inverted_at (c : PTm 2) (g u w : PTm n) :
    Γ ⊢[PRAAx] inst2 (inverted c) g (pairT u w) ≐
      inst2 c (inst2 (permutation true) zero (pairT g u)) w := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT u w] (inverted c) ≐ _
  simp only [inverted,subst_inst2,subst_pairT,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2]

theorem transpose_kernel (c : PTm 2) (d f w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] matEq (transpose (centralKernel c N u w) N N)
      (centralKernel (inverted c) N u (pairT u w)) N N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp] using [subst_total,subst_args,subst_rationalEq,subst_cell,
    subst_transpose,subst_centralKernel]
  refine rationalEq_of_eq ((transpose_lookup _ _ _ _ _ hi hj).eqTrans
    ((centralKernel_at c _ _ hj hi).eqTrans (Prf.eqSymm ?_)))
  refine (centralKernel_at (inverted c) _ _ hi hj).eqTrans ((inverted_at c _ _ _).eqTrans ?_)
  exact congrInst2 c ((congrInst2 _ (relative_self hq hp hi).eqSymm (.eqRefl _)).eqTrans
    (permutation_difference true hq hp hi hj hi)) (.eqRefl _)

theorem kernel_symmetric (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] inversionInvariant c (total q p d f) (args q p d f) w) :
    Γ ⊢[PRAAx] symmetric (centralKernel c (total q p d f) (args q p d f) w) (total q p d f) :=
  symmetric_of_matEq_transpose (matEq_trans (transpose_kernel c d f w hq hp) (kernel_ext hq hp h))

theorem kernel_symmetric_iff (c : PTm 2) (d f w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] Fm.iff (symmetric (centralKernel c N u w) N) (inversionInvariant c N u w) :=
  .andI (.impI (kernel_faithful hq.wk hp.wk (matEq_trans
    (matEq_symm (transpose_kernel c d f w hq.wk hp.wk)) (symmetric_to_matEq_transpose Prf.hyp0))))
    (.impI (kernel_symmetric hq.wk hp.wk Prf.hyp0))

theorem kernel_normal (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w) :
    let N := total q p d f
    let K := centralKernel c N (args q p d f) w
    Γ ⊢[PRAAx] commutes K (transpose K N N) N :=
  commute_congr (transpose_kernel c d f w hq hp)
    (kernel_commutes (inverted c) (pairT (args q p d f) w) hq hp hc)

theorem symmetric_of_central (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (idem : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f)) :
    Γ ⊢[PRAAx] symmetric (centralKernel c (total q p d f) (args q p d f) w) (total q p d f) :=
  symmetric_of_normal_idempotent (kernel_normal hq hp hc) idem

#print axioms kernel_row
#print axioms kernel_idempotent_iff
#print axioms kernel_symmetric_iff
#print axioms symmetric_of_central

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
