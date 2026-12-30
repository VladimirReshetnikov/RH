import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularResponse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalModularFrame

/-! # Modular collapse of regular kernels

If relative position disappears modulo ℓ^e, the kernel factors to that
precision through the rank of the small table indexed by copy numbers.
The size of the group does not enter the resulting denominator bound. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation_range)
open GaussianRationalPermutationSum (range_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalCoordinateProjection (rows columns subst_rows subst_columns pullback_factor_at)
open RationalDivision (subtract subst_subtract rationalEq_trans rationalEq_of_eq rationalEq_subtract_congr)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selected_factorization selectedRank)
open RationalKroneckerProduct (kron_quo_lt)
open RationalLocalClearing (clearCost cost_after_division)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub_at subst_matSub)
open RationalMatrixValuation (modAt bound boundRow)
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K : PTm 2}
  {m k N z ℓ e T s B C g a b q p d f : PTm n}

def blockEntry (K : PTm 2) (ℓ e z T a b g : PTm n) :=
  atLeast ℓ (ZT.ofNat e) (subtract (inst2 K (pairT a (pairT b g)) z) (cell T a b))

def blockCell (K : PTm 2) (ℓ e z T N a b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ blockEntry K (Syn.shift ℓ) (Syn.shift e)
    (Syn.shift z) (Syn.shift T) (Syn.shift a) (Syn.shift b) (var 0))

def blockRow (K : PTm 2) (ℓ e z T k N a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ blockCell K (Syn.shift ℓ) (Syn.shift e)
    (Syn.shift z) (Syn.shift T) (Syn.shift N) (Syn.shift a) (var 0))

def blockConstant (K : PTm 2) (ℓ e z T m k N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ blockRow K (Syn.shift ℓ) (Syn.shift e)
    (Syn.shift z) (Syn.shift T) (Syn.shift k) (Syn.shift N) (var 0))

ipra_subst blockEntry [subst_atLeast,ZT.subst_ofNat,subst_subtract,subst_inst2,subst_pairT,subst_cell]
ipra_subst blockCell [subst_blockEntry,Syn.subst_shift,Syn.shift_subst]
ipra_subst blockRow [subst_blockCell,Syn.subst_shift,Syn.shift_subst]
ipra_subst blockConstant [subst_blockRow,Syn.subst_shift,Syn.shift_subst]

theorem block_at (h : Γ ⊢[PRAAx] blockConstant K ℓ e z T m k N)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b k) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] blockEntry K ℓ e z T a b g := by
  ipra_elim h at a with [ha] using [blockConstant,subst_blockRow]
    at b with [hb] using [blockRow,subst_blockCell]
    at g with [hg] using [blockCell,subst_blockEntry]

def blockNumber : PTm 2 := quo (var 0) (var 1)

theorem blockNumber_at (i N : PTm n) : inst2 blockNumber i N = quo i N := by
  simp [blockNumber,inst2,quo]

theorem block_congruence (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (h : Γ ⊢[PRAAx] blockConstant K ℓ e z T m k (total q p d f))
    (fac : Γ ⊢[PRAAx] matEq (matMul B C m s k) T m k) :
    let N := total q p d f
    let W := kernel K m k N (args q p d f) z
    let X := matMul (rows blockNumber (m*N) m N) B (m*N) m s
    let Y := matMul C (columns blockNumber (k*N) k N) s k (k*N)
    Γ ⊢[PRAAx] modAt ℓ e W (matMul X Y (m*N) s (k*N)) (m*N) (k*N) := by
  dsimp only [modAt,bound,boundRow]
  ipra_enter [hi,hj] with [hq,hp,primeℓ,h,fac] using [subst_blockConstant,subst_prime,
    subst_matEq,subst_matMul,subst_rows,subst_columns,subst_total,subst_kernel,
    subst_args,subst_matSub,subst_atLeast,subst_cell]
  ipra_scope [i,j] sh Δ shifting [q,p,d,f,m,k,z]
  let N := total q' p' d' f'
  have hn := Common.pos_of_one_le (total_pos d' f' hq hp)
  have perm := permutation_range true hq hp (div_mod_at (x := i) hn).andE₂
  have hg := range_at _ _ _ _ perm (div_mod_at (x := j) hn).andE₂
  have ha := kron_quo_lt hi
  have hb := kron_quo_lt hj
  have ra : Δ ⊢[PRAAx] lt (inst2 blockNumber i N) m' := by rw [blockNumber_at]; exact ha
  have rb : Δ ⊢[PRAAx] lt (inst2 blockNumber j N) k' := by rw [blockNumber_at]; exact hb
  have read := pullback_factor_at fac hi hj ra rb
  simp only [blockNumber_at] at read
  have val := block_at h ha hb hg
  unfold blockEntry at val
  refine floor_of_equal _ _ _ _ primeℓ ?_ val
  refine rationalEq_trans (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj)) ?_
  exact rationalEq_subtract_congr (rationalEq_of_eq (kernel_at K (args q' p' d' f') z' hi hj)) read

theorem block_cost (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (h : Γ ⊢[PRAAx] blockConstant K ℓ e z T m k (total q p d f))
    (iw : let N := total q p d f
          Γ ⊢[PRAAx] integralRect ℓ (kernel K m k N (args q p d f) z) (m*N) (k*N)) :
    let N := total q p d f
    let W := kernel K m k N (args q p d f) z
    Γ ⊢[PRAAx] le (clearCost ℓ (scaleMat (pInvPow ℓ e) W (m*N) (k*N)) (m*N) (k*N))
      (selectedRank (identityMat m) T m k * e) := by
  have fac := selected_factorization _ T m k (sym (Γ := Γ) m) (pivots m)
  exact cost_after_division primeℓ iw (block_congruence hq hp primeℓ h fac.andE₂.andE₁)

#print axioms block_at
#print axioms blockNumber_at
#print axioms block_congruence
#print axioms block_cost

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
