import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularIdeal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularOrbit

/-! # The orthogonal projector onto the two-sided ideal of the seeds

Translate the first group index on the columns for a left translation,
and both group indices for conjugation. At the two identity indices
the columns recover the original seeds. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks
    conjugation permutes_conjugation)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image)
open RationalIndependentColumns (commutes_selected column_mul)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowBody)
open RationalOrthogonalBasis (colVec colVec_at colVec_congr_matEq subst_colVec)
open RationalPermutationMatrix (matrix subst_matrix invariantRect invariantRectRow intertwines
  transpose_intertwines)
open RationalPermutationSum (cartesian cartesian_permutes copies copies_permutes permutes_identity)
open private reverse_perm from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntertwining

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g i j : PTm n}

theorem orbit_left (S r : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let x := pairT g u
    Γ ⊢[PRAAx] invariantRect (permutation true) (cartesian (copies (permutation true)) (var 0))
      (orbit S N r u) N (r*N*N) x (orbitData N x x) := by
  dsimp only [invariantRect,invariantRectRow]
  ipra_enter [hi,hj] with [hq,hp,hg] using [subst_total,subst_args,subst_rationalEq,
    subst_cell,subst_orbit,subst_inst2,subst_orbitData]
  ipra_scope [i,j] sh Δ shifting [q,p,d,f,g]
  let N := total q' p' d' f'
  let x := pairT g' (args q' p' d' f')
  have pos := Common.pos_of_one_le (total_pos d' f' hq hp)
  have perm := (permutes_ranks hq hp hg).andE₂.andE₁
  have a := (div_mod_at (x := quo j N) pos).andE₂
  refine rationalEq_of_eq ((orbit_move _ _ perm (permutes_identity N x).andE₁
    (range_at _ _ _ _ perm hi) hj).eqTrans ?_)
  exact (cell_congr (.eqRefl _) (orbitIndex_left hq hp hg hi a (rem j N)) (.eqRefl _)).eqTrans
    (orbit_at _ _ hi hj).eqSymm

theorem orbit_conjugate (S r : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let x := pairT g u
    let shift := permutation true
    Γ ⊢[PRAAx] invariantRect conjugation (cartesian (copies shift) shift)
      (orbit S N r u) N (r*N*N) x (orbitData N x x) := by
  dsimp only [invariantRect,invariantRectRow]
  ipra_enter [hi,hj] with [hq,hp,hg] using [subst_total,subst_args,subst_rationalEq,
    subst_cell,subst_orbit,subst_inst2,subst_orbitData]
  ipra_scope [i,j] sh Δ shifting [q,p,d,f]
  let N := total q' p' d' f'
  have pos := Common.pos_of_one_le (total_pos d' f' hq hp)
  have perm := (permutes_ranks hq hp hg).andE₂.andE₁
  have a := (div_mod_at (x := quo j N) pos).andE₂
  have b := (div_mod_at (x := j) pos).andE₂
  have h := range_at _ _ _ _ (permutes_conjugation hq hp hg).andE₁ hi
  refine rationalEq_of_eq ((orbit_move _ _ perm perm h hj).eqTrans ?_)
  exact (cell_congr (.eqRefl _) (orbitIndex_conjugate hq hp hg hi a b) (.eqRefl _)).eqTrans
    (orbit_at _ _ hi hj).eqSymm

theorem ideal_commutes (S r : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    let x := pairT g u
    Γ ⊢[PRAAx] commutes (ideal S N r u) (matrix (permutation true) N x) N ⋏
      commutes (ideal S N r u) (matrix conjugation N x) N := by
  intro N u x
  have pos := total_pos d f hq hp
  have left := reverse_perm (permutes_ranks hq hp hg)
  have conj := permutes_conjugation hq hp hg
  have blocks := copies_permutes r pos left
  have a := cartesian_permutes pos blocks (permutes_identity N x)
  have b := cartesian_permutes pos blocks left
  have fwd := orbit_left S r hq hp hg
  have both := orbit_conjugate S r hq hp hg
  exact .andI (commutes_selected (intertwines left a fwd) (transpose_intertwines left a fwd))
    (commutes_selected (intertwines conj b both) (transpose_intertwines conj b both))

theorem ideal_twoSided (S r d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] twoSided (ideal S N r u) N u := by
  dsimp only [twoSided]
  ipra_enter [hg] with [hq,hp] using [subst_total,subst_args,subst_commutes,subst_ideal,subst_matrix]
  exact ideal_commutes _ _ hq hp hg

theorem seed_column (S : PTm n) {r : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j r)
    (d f : PTm n) :
    let N := total q p d f
    let W := orbit S N r (args q p d f)
    Γ ⊢[PRAAx] matEq (colVec S N j) (colVec W N ((j*N+zero)*N+zero)) N one := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hz] with [hq,hp,hj] using [subst_total,subst_args,subst_colVec,subst_orbit,
    subst_rationalEq,subst_cell]
  have e := le_antisymm (Common.le_of_lt_succ hz) (zero_le _)
  ipra_rw [e] using [subst_rationalEq,subst_cell]
  ipra_scope [i,z] sh Δ shifting [d,f]
  have pos := total_pos d' f' hq hp
  apply rationalEq_of_eq
  refine (colVec_at _ _ _ _ hi).eqTrans ?_
  refine Prf.eqTrans ?_ (colVec_at _ _ _ _ hi).eqSymm
  exact ((orbit_packed _ _ hi hj pos pos).eqTrans
    (cell_congr (.eqRefl _) (orbitIndex_zero hq hp hi) (.eqRefl _))).eqSymm

theorem ideal_fixes (S r d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] matEq (matMul (ideal S N r u) S N N r) S N r := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp] using [subst_total,subst_args,subst_matMul,subst_ideal,
    subst_rationalEq,subst_cell]
  ipra_scope [i,j] sh Δ shifting [q,p,d,f,S,r]
  let N := total q' p' d' f'
  let W := orbit S' N r' (args q' p' d' f')
  let P := ideal S' N r' (args q' p' d' f')
  have pos := total_pos d' f' hq hp
  have hk := Order.mul_add_lt_mul (Order.mul_add_lt_mul hj (show Δ ⊢[PRAAx] lt zero N from pos))
    (show Δ ⊢[PRAAx] lt zero N from pos)
  have fix := (image W (r'*N*N) (sym (Γ := Δ) N) (pivots N)).andE₂.andE₂
  have a := seed_column S' hq hp hj d' f'
  have e := matEq_trans (matEq_symm (column_mul P S' N N r' j hj))
    (matEq_trans (matMul_congr_right P N N one a) (matEq_trans (column_mul P W N N _ _ hk)
      (matEq_trans (colVec_congr_matEq fix hk) (matEq_symm a))))
  exact rationalEq_trans (rationalEq_of_eq (colVec_at _ _ _ _ hi).eqSymm)
    (rationalEq_trans (matEq_at e hi (le_refl one)) (rationalEq_of_eq (colVec_at _ _ _ _ hi)))

theorem ideal_coefficients (S r d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let P := ideal S N r u
    let w := pairT P zero
    Γ ⊢[PRAAx] matEq P (centralKernel rowBody N u w) N N ⋏
      central rowBody N u w ⋏ convolutionIdempotent rowBody N u w :=
  selected_coefficients hq hp (ideal_twoSided S r d f hq hp)

#print axioms ideal_coefficients
#print axioms ideal_twoSided
#print axioms ideal_fixes

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
