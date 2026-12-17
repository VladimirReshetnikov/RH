import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredReadout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularReadout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularSpan

/-! # Local measurements of a restricted regular action

Restricting the input of an intertwiner keeps the integral action on
its output. In particular, a relative kernel applied to the selected
basis of another relative kernel gives a measurement with integral
translates, even when the selected basis has denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (selectedProjector selectedRank reader selected_factorization)
open RationalLocalClearing (integralTranslates integralTranslatedColumns integralTranslates_on_columns
  integralTranslates_congr Readout)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis)
open RationalProjectedEnergy (preserves preserves_at subst_preserves)
open RationalFullRankSolver (fullColumns full_of_left_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

namespace RationalInvariantSubspace

variable {U D : PTm 2} {E B L A l m r N y x : PTm n}

/-- The intertwining law is needed only on the columns of the subspace basis. -/
theorem restricted_translates
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] preserves U E N m y)
    (tr : Γ ⊢[PRAAx] integralTranslatedColumns U D ℓ A B l m r N y x) :
    Γ ⊢[PRAAx] integralTranslates (action U) D ℓ (matMul A B l m r) l r N (data B L m r y) x := by
  unfold integralTranslates
  ipra_enter [hi] with [split,fixed,comm] using [subst_matEq,subst_matMul,subst_preserves,
    subst_inst2,subst_data]
  ipra_scope i sh Δ shifting [A,B,L,l,m,r,y]
  have out := tr.allOpen.wk.impE hi
  refine .andI ?_ out.andE₂
  ipra_rw [eval_action] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_assoc A' B' _ l' m' r' r')
    (matEq_trans (matMul_congr_right A' l' m' r' (intertwine split fixed (preserves_at comm hi)))
      out.andE₁)

theorem selected_translates (W m k : PTm n)
    (comm : Γ ⊢[PRAAx] preserves U (selectedProjector (identityMat m) W m k) N m y)
    (tr : Γ ⊢[PRAAx] integralTranslates U D ℓ A l m N y x) :
    let G := identityMat m
    let r := selectedRank G W m k
    let B := absorbBasis G zero W m zero k
    let L := reader G W m k r
    Γ ⊢[PRAAx] integralTranslates (action U) D ℓ (matMul A B l m r) l r N (data B L m r y) x := by
  intro G r B L
  have img := selected_image (Γ := Γ) G W m k (RationalIdentityMetric.sym m)
    (RationalIdentityMetric.pivots m)
  exact restricted_translates img.andE₂.andE₂.andE₁ img.andE₂.andE₂.andE₂ comm
    (integralTranslates_on_columns B r tr)

#print axioms restricted_translates
#print axioms selected_translates

end RationalInvariantSubspace

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalInvariantSubspace (selected_translates)

variable {q p : PTm n}

theorem translates_of_local {D : PTm 2} {A l m N u x : PTm n}
    (h : Γ ⊢[PRAAx] localAction D ℓ A l m N u x) :
    Γ ⊢[PRAAx] integralTranslates (action (permutation true)) D ℓ A l (m*N) N (data m N u) x := by
  unfold integralTranslates
  ipra_enter [hg] using [subst_matEq,subst_matMul,subst_inst2,subst_data]
  refine .andI ?_ (h.allOpen.wk.impE hg).andE₂
  ipra_rw [eval_action] using [subst_matEq,subst_matMul]
  exact (h.allOpen.wk.impE hg).andE₁

theorem span_translates (K R : PTm 2) (m k l d f z x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    let N := total q p d f
    let u := args q p d f
    let W := kernel K m k N u z
    let A := kernel R l m N u x
    let G := identityMat (m*N)
    let r := selectedRank G W (m*N) (k*N)
    let B := absorbBasis G zero W (m*N) zero (k*N)
    let L := reader G W (m*N) (k*N) r
    let D := action (permutation true)
    let y := RationalInvariantSubspace.data B L (m*N) r (data m N u)
    Γ ⊢[PRAAx] integralTranslates (RationalInvariantSubspace.action D) D ℓ
      (matMul A B (l*N) (m*N) r) (l*N) r N y (data l N u) := by
  intro N u W A G r B L D y
  exact selected_translates W (m*N) (k*N) (preserves_span K m k d f z hq hp)
    (translates_of_local (local_kernel R l m d f x hq hp hℓ))

theorem identity_translates (m d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    let N := total q p d f
    let D := action (permutation true)
    let x := data m N (args q p d f)
    Γ ⊢[PRAAx] integralTranslates D D ℓ (identityMat (m*N)) (m*N) (m*N) N x x := by
  dsimp only [integralTranslates]
  ipra_enter [hg] with [hq,hp,hℓ] using [subst_matEq,subst_matMul,subst_inst2,subst_identityMat,
    subst_integralRect,subst_prime,subst_data,subst_total,subst_args]
  refine .andI (matEq_trans (matMul_id_left _ _ _) (matEq_symm (matMul_id_right _ _ _))) ?_
  ipra_rw [eval_action] using [subst_integralRect]
  exact RationalPermutationMatrix.matrix_integral hℓ (inverse_copies (Syn.shift m) hq hp hg).andE₁

/-- Using the ambient coordinates as the measurement requires no extra rank test. -/
theorem basis_readout (K : PTm 2) (m k d f z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    let N := total q p d f
    let u := args q p d f
    let W := kernel K m k N u z
    let G := identityMat (m*N)
    let r := selectedRank G W (m*N) (k*N)
    let B := absorbBasis G zero W (m*N) zero (k*N)
    let L := reader G W (m*N) (k*N) r
    let D := action (permutation true)
    let y := RationalInvariantSubspace.data B L (m*N) r (data m N u)
    let t := Readout.ofRows D ℓ B (m*N) r (data m N u)
    Γ ⊢[PRAAx] t.checks (RationalInvariantSubspace.action D) ℓ B (m*N) r N y := by
  intro N u W G r B L D y t
  have split := selected_factorization (Γ := Γ) G W (m*N) (k*N)
    (RationalIdentityMetric.sym _) (RationalIdentityMetric.pivots _)
  have tr := selected_translates W (m*N) (k*N) (preserves_span K m k d f z hq hp)
    (identity_translates m d f hq hp hℓ)
  exact Readout.ofRows_checks hℓ (full_of_left_inverse split.andE₂.andE₂)
    (integralTranslates_congr (matMul_id_left B (m*N) r) tr)

#print axioms identity_translates
#print axioms basis_readout
#print axioms translates_of_local
#print axioms span_translates

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
