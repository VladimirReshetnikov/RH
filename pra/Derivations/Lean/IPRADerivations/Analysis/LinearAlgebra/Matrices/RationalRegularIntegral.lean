import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrigin

/-! # Local tests on the same columns used for the metric

The local map A need only intertwine each translation with an
integral operator. Apply it first at the identity rank of each
block. The basis selection is independent of A and of the prime. -/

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
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalPermutationSum (copies_block)
open RationalPermutationMatrix (intertwines column_integral matrix subst_matrix)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalOrthogonalBasis (colVec subst_colVec absorbBasis)
open RationalIndependentColumns (integralColumns integral_basis selectedRank)

variable {ℓ A L W m k N i : PTm n}

def originIntegral (ℓ A W L m k N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ integralRect (Syn.shift ℓ)
    (matMul (Syn.shift A) (colVec (Syn.shift W) (Syn.shift m) (var 0 * Syn.shift N + zero))
      (Syn.shift L) (Syn.shift m) one) (Syn.shift L) one)

ipra_subst originIntegral [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_matMul,subst_colVec]

theorem integral_at_origin (h : Γ ⊢[PRAAx] originIntegral ℓ A W L m k N)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul A (colVec W m (i*N+zero)) L m one) L one := by
  ipra_elim h at i with [hi] using [originIntegral,subst_integralRect,subst_matMul,subst_colVec]

def localAt (ℓ A L m N u g D : PTm n) :=
  let U := matrix (copies (permutation true)) (m*N) (pairT N (pairT g u))
  matEq (matMul A U L (m*N) (m*N)) (matMul D A L L (m*N)) L (m*N) ⋏ integralRect ℓ D L L

ipra_subst localAt [subst_matEq,subst_matMul,subst_matrix,subst_integralRect]

def localAction (D : PTm 2) (ℓ A L m N u x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ localAt (Syn.shift ℓ) (Syn.shift A) (Syn.shift L)
    (Syn.shift m) (Syn.shift N) (Syn.shift u) (var 0) (inst2 D (var 0) (Syn.shift x)))

ipra_subst localAction [Syn.shift_subst,Syn.subst_shift,subst_localAt,subst_inst2]

theorem local_at {D : PTm 2} {u x : PTm n}
    (h : Γ ⊢[PRAAx] localAction D ℓ A L m N u x) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] localAt ℓ A L m N u g (inst2 D g x) := by
  ipra_elim h at g with [hg] using [localAction,subst_localAt,subst_inst2]

theorem translated_integral (K : PTm 2) (z : PTm n) {D : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ)
    (hi : Γ ⊢[PRAAx] lt i k) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (eq : Γ ⊢[PRAAx] localAt ℓ A L m (total q p d f) (args q p d f) g D)
    (seed : Γ ⊢[PRAAx] originIntegral ℓ A (kernel K m k (total q p d f) (args q p d f) z)
      L (m*total q p d f) k (total q p d f)) :
    let N := total q p d f
    let W := kernel K m k N (args q p d f) z
    Γ ⊢[PRAAx] integralRect ℓ (matMul A (colVec W (m*N) (i*N+g)) L (m*N) one) L one := by
  intro N W
  have pos := total_pos d f hq hp
  have l := inverse_copies m hq hp hg
  have r := inverse_copies k hq hp hg
  have act := intertwines l r (kernel_invariant K m k z hq hp hg)
  have first : Γ ⊢[PRAAx] lt zero N := pos
  have e := column_integral r act (Order.mul_add_lt_mul hi first) hℓ eq.andE₁ eq.andE₂
    (integral_at_origin seed hi)
  have shift := (copies_block (permutation false) i (pairT g (args q p d f)) pos first).eqTrans
    (congrAdd (.eqRefl _) (permutation_zero hq hp hg))
  ipra_rw [shift] at e using [subst_integralRect,subst_matMul,subst_colVec]
  exact e

theorem basis_integral (K : PTm 2) (z : PTm n) {D : PTm 2} {x : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hℓ : Γ ⊢[PRAAx] prime ℓ)
    (act : Γ ⊢[PRAAx] localAction D ℓ A L m (total q p d f) (args q p d f) x)
    (seed : Γ ⊢[PRAAx] originIntegral ℓ A (kernel K m k (total q p d f) (args q p d f) z)
      L (m*total q p d f) k (total q p d f)) :
    let N := total q p d f
    let W := kernel K m k N (args q p d f) z
    let G := identityMat (m*N)
    let r := selectedRank G W (m*N) (k*N)
    let B := absorbBasis G zero W (m*N) zero (k*N)
    Γ ⊢[PRAAx] integralRect ℓ (matMul A B L (m*N) r) L r := by
  dsimp only
  refine integral_basis hℓ ?_
  unfold integralColumns
  ipra_enter [hj] with [hq,hp,hℓ,act,seed] using [subst_prime,subst_integralRect,subst_colVec,
    subst_matMul,subst_originIntegral,subst_localAction,subst_kernel,subst_total,subst_args]
  ipra_scope j sh Δ shifting [d,f,z]
  have hn := Common.pos_of_one_le (total_pos d' f' hq hp)
  have hi := Division.quo_lt_of_lt_mul hn (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have qr := div_mod_at (x := j) hn
  have e := translated_integral K z' hq hp hℓ hi qr.andE₂ (local_at act qr.andE₂) seed
  have back := (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm
  ipra_rw [back] at e using [subst_integralRect,subst_matMul,subst_colVec]
  exact e

#print axioms translated_integral
#print axioms basis_integral

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
