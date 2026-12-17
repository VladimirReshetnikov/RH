import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationLength
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrigin

/-! # It suffices to bound the first column of each kernel block

Translate the identity rank in the same block to the requested
column. The action preserves squared length. Selection retains
original columns and hence the bound without any extra factor. -/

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
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation_zero)
open RationalPermutationSum (copies_block)
open RationalPermutationMatrix (intertwines isometry column_length)
open RationalOrthogonalBasis (colVec subst_colVec rationalLE_of_rationalEq_left absorbBasis subMat_full)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalIndependentColumns (selectedRank columnCap independent_short_columns cap_congr)
open RationalIdentityMetric (sym pivots)

variable {i j N k m G W a : PTm n}

def originCap (G W m k N a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    rationalLE (quadForm (Syn.shift G)
      (colVec (Syn.shift W) (Syn.shift m) (var 0 * Syn.shift N + zero)) (Syn.shift m)) (Syn.shift a))

ipra_subst originCap [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_quadForm,subst_colVec]

theorem origin_at (h : Γ ⊢[PRAAx] originCap G W m k N a) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (colVec W m (i*N+zero)) m) a := by
  ipra_elim h at i with [hi] using [originCap,subst_rationalLE,subst_quadForm,subst_colVec]

theorem origin_length (K : PTm 2) (m k z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i k) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    let W := kernel K m k N (args q p d f) z
    let len := fun t => quadForm (identityMat (m*N)) (colVec W (m*N) t) (m*N)
    Γ ⊢[PRAAx] rationalEq (len (i*N+zero)) (len (i*N+g)) := by
  intro N W len
  have pos := total_pos d f hq hp
  have l := inverse_copies m hq hp hg
  have r := inverse_copies k hq hp hg
  have eq := intertwines l r (kernel_invariant K m k z hq hp hg)
  have first : Γ ⊢[PRAAx] lt zero N := pos
  have e := column_length r (isometry l) eq (Order.mul_add_lt_mul hi first)
  have shift := (copies_block (permutation false) i (pairT g (args q p d f)) pos first).eqTrans
    (congrAdd (.eqRefl _) (permutation_zero hq hp hg))
  ipra_rw [shift] at e using [subst_rationalEq,subst_quadForm,subst_colVec]
  exact e

theorem all_lengths (K : PTm 2) (m k z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (cap : Γ ⊢[PRAAx] originCap (identityMat (m*total q p d f))
      (kernel K m k (total q p d f) (args q p d f) z) (m*total q p d f) k (total q p d f) a) :
    let N := total q p d f
    Γ ⊢[PRAAx] columnCap (identityMat (m*N)) (kernel K m k N (args q p d f) z) (m*N) (k*N) a := by
  dsimp only [columnCap]
  ipra_enter [hj] with [hq,hp,cap] using [subst_rationalLE,subst_quadForm,subst_colVec,
    subst_originCap,subst_identityMat,subst_kernel,subst_total,subst_args]
  ipra_scope j sh Δ shifting [m,k,z,d,f]
  have hn := Common.pos_of_one_le (total_pos d' f' hq hp)
  have hi := Division.quo_lt_of_lt_mul hn (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have qr := div_mod_at (x := j) hn
  have eq := origin_length K m' k' z' hq hp hi qr.andE₂
  have back := (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm
  dsimp only at eq
  ipra_rw [back] at eq using [subst_rationalEq,subst_quadForm,subst_colVec]
  exact rationalLE_of_rationalEq_left eq (origin_at cap hi)

theorem basis_lengths (K : PTm 2) (m k z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (cap : Γ ⊢[PRAAx] originCap (identityMat (m*total q p d f))
      (kernel K m k (total q p d f) (args q p d f) z) (m*total q p d f) k (total q p d f) a) :
    let N := total q p d f
    let W := kernel K m k N (args q p d f) z
    let G := identityMat (m*N)
    let r := selectedRank G W (m*N) (k*N)
    Γ ⊢[PRAAx] columnCap G (absorbBasis G zero W (m*N) zero (k*N)) (m*N) r a := by
  intro N W G r
  have full := all_lengths K m k z hq hp cap
  have sel := independent_short_columns G W (m*N) (k*N) r a (sym _) (pivots _) (le_refl _) full
  exact cap_congr (subMat_full _ _ _) sel.andE₂

#print axioms origin_length
#print axioms all_lengths
#print axioms basis_lengths

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
