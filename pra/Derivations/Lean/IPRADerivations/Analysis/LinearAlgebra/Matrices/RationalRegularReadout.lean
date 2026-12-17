import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularLength
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationEntries

/-! # One basis for the metric and the local images

When the local map is itself given by a relative kernel, the
translation on its output is automatically integral. Both estimates
then reduce to the first column of each block. Changing the local
map or the prime has no effect on the basis. -/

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

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalPermutationMatrix (intertwines matrix_integral)
open RationalMatrixAlgebra (integralRect matEq_symm)
open RationalOrthogonalBasis (absorbBasis)
open RationalIndependentColumns (selectedRank columnCap)

variable {ℓ : PTm n}

theorem local_kernel (R : PTm 2) (l m d f x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    let N := total q p d f
    let u := args q p d f
    let A := kernel R l m N u x
    Γ ⊢[PRAAx] localAction (action (permutation true)) ℓ A (l*N) m N u (data l N u) := by
  dsimp only [localAction]
  ipra_enter [hg] with [hq,hp,hℓ] using [subst_localAt,subst_prime,subst_inst2,subst_data,
    subst_kernel,subst_total,subst_args]
  ipra_rw [eval_action] using [subst_localAt]
  have out := inverse_copies (Syn.shift l) hq hp hg
  have src := inverse_copies (Syn.shift m) hq hp hg
  exact .andI (matEq_symm (intertwines out src (kernel_invariant R _ _ _ hq hp hg)))
    (matrix_integral hℓ out.andE₁)

theorem short_integral (K R : PTm 2) (m k l d f z x a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    let N := total q p d f
    let u := args q p d f
    let W := kernel K m k N u z
    let A := kernel R l m N u x
    let G := identityMat (m*N)
    let r := selectedRank G W (m*N) (k*N)
    let B := absorbBasis G zero W (m*N) zero (k*N)
    Γ ⊢[PRAAx] originCap G W (m*N) k N a ⟶ originIntegral ℓ A W (l*N) (m*N) k N ⟶
      columnCap G B (m*N) r a ⋏ integralRect ℓ (matMul A B (l*N) (m*N) r) (l*N) r := by
  intro N u W A G r B
  have ready := local_kernel R l m d f x hq hp hℓ
  ipra_enter [cap,seed] with [hq,hp,hℓ,ready]
  exact .andI (basis_lengths K m k z hq hp cap) (basis_integral K z hq hp hℓ ready seed)

#print axioms local_kernel
#print axioms short_integral

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
