import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularComplement

/-! # Central coefficients of two-sided ideals

Left translation and conjugation generate the translations on both
sides. Commutation with the former determines the entire matrix from
the row at the identity. Commutation with the latter makes this row
central. For a projector, the resulting coefficient is idempotent
under convolution, even if the original generators were dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks relative_self
    zero_product conjugation permutes_conjugation conjugation_at conjugation_product)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent idempotent_congr selectedProjector selected_projector)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowBody)
open RationalPermutationMatrix (matrix subst_matrix invariant_of_commutes invariant_at)
open private reverse_perm from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntertwining

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N u g q p d f B k : PTm n}

def twoSided (P N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (commutes (Syn.shift P) (matrix (permutation true) (Syn.shift N) (pairT (var 0) (Syn.shift u)))
      (Syn.shift N) ⋏
    commutes (Syn.shift P) (matrix conjugation (Syn.shift N) (pairT (var 0) (Syn.shift u)))
      (Syn.shift N)))

ipra_subst twoSided [Syn.shift_subst,Syn.subst_shift,subst_commutes,subst_matrix]

theorem twoSided_at (h : Γ ⊢[PRAAx] twoSided P N u) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] commutes P (matrix (permutation true) N (pairT g u)) N ⋏
      commutes P (matrix conjugation N (pairT g u)) N := by
  ipra_elim h at g with [hg] using [twoSided,subst_commutes,subst_matrix]

theorem twoSided_kernel (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] twoSided P (total q p d f) (args q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq P (centralKernel rowBody N (args q p d f) (pairT P zero)) N N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp,h] using [subst_twoSided,subst_total,subst_args,subst_rationalEq,
    subst_cell,subst_centralKernel]
  have perm := reverse_perm (permutes_ranks hq hp hi)
  have inv := invariant_of_commutes perm (twoSided_at h hi).andE₁
  refine rationalEq_trans (rationalEq_symm (invariant_at inv hi hj)) (rationalEq_of_eq ?_)
  refine (cell_congr (.eqRefl _) (relative_self hq hp hi) (.eqRefl _)).eqTrans ?_
  exact ((centralKernel_at rowBody _ _ hi hj).eqTrans (RationalMatrixFamilies.row_at _ _ _)).eqSymm

theorem twoSided_central (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] twoSided P (total q p d f) (args q p d f)) :
    Γ ⊢[PRAAx] central rowBody (total q p d f) (args q p d f) (pairT P zero) := by
  unfold central centralRow
  ipra_enter [hi,hj] with [hq,hp,h] using [subst_twoSided,subst_total,subst_args,subst_rationalEq,
    subst_inst2]
  have inv := invariant_of_commutes (permutes_conjugation hq hp hi) (twoSided_at h hi).andE₂
  ipra_scope [i,j] sh Δ shifting [d,f]
  have pos := total_pos d' f' hq hp
  have fixed := (conjugation_at hq hp hi pos).eqTrans
    ((congrInst2 _ (zero_product hq hp hi) (.eqRefl _)).eqTrans (relative_self hq hp hi))
  have eq := invariant_at inv pos (range_at _ _ _ _ (permutes_ranks hq hp hi).andE₁ hj)
  refine rationalEq_trans (rationalEq_of_eq (RationalMatrixFamilies.row_at _ _ _)) ?_
  refine rationalEq_trans (rationalEq_symm eq) (rationalEq_of_eq ?_)
  exact (cell_congr (.eqRefl _) fixed (conjugation_product hq hp hi hj)).eqTrans
    (RationalMatrixFamilies.row_at _ _ _).eqSymm

theorem twoSided_idempotent (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] twoSided P (total q p d f) (args q p d f))
    (idem : Γ ⊢[PRAAx] idempotent P (total q p d f)) :
    Γ ⊢[PRAAx] convolutionIdempotent rowBody (total q p d f) (args q p d f) (pairT P zero) :=
  (kernel_idempotent_iff rowBody d f (pairT P zero) hq hp).andE₁.impE
    (idempotent_congr (twoSided_kernel hq hp h) idem)

theorem selected_coefficients (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] twoSided (selectedProjector (identityMat (total q p d f)) B (total q p d f) k)
      (total q p d f) (args q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let P := selectedProjector (identityMat N) B N k
    let w := pairT P zero
    Γ ⊢[PRAAx] matEq P (centralKernel rowBody N u w) N N ⋏
      central rowBody N u w ⋏ convolutionIdempotent rowBody N u w := by
  intro N u P w
  have proj := selected_projector (identityMat N) B N k (sym (Γ := Γ) N) (pivots N)
  exact .andI (twoSided_kernel hq hp h) (.andI (twoSided_central hq hp h)
    (twoSided_idempotent hq hp h proj.andE₁.andE₁))

#print axioms twoSided_kernel
#print axioms twoSided_central
#print axioms twoSided_idempotent
#print axioms selected_coefficients

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
