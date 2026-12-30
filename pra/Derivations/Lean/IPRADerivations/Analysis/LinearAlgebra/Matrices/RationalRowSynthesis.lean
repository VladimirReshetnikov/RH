import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Synthesis from weighted families and its adjoint

A column is a sum of contributions with the same input index.
Repeated addresses are allowed. When the evaluations factor through
a common source L, one can normalize the coefficient table before
applying L, with no assumption on the rank of L. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalFullRankSolver (fullColumns full_of_recovery)
open RationalLiftCompression (adjointImage energy_pairing_nonzero pairing)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTranspose (integralRect_transpose transpose_transpose)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy (energy)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E F : PTm 2}
  {s m x G H V k d L p C t K c : PTm n}

def synthesis (h w E : PTm 2) (s m x : PTm n) := transpose (combine h w E s m x) s m

ipra_subst synthesis [subst_transpose,subst_combine]

def integralInputs (p : PTm n) (h w E : PTm 2) (s m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := (var 0 : PTm (n+1))
    let r := inst2 h i (Syn.shift x)
    integralRect (Syn.shift p) (inst2 w i (Syn.shift x)) one r ⋏
      integralRect (Syn.shift p) (inst2 E i (Syn.shift x)) r (Syn.shift m))

ipra_subst integralInputs [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_integralRect]

theorem integralInputs_at {i : PTm n} (a : Γ ⊢[PRAAx] integralInputs p h w E s m x)
    (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] integralRect p (inst2 w i x) one (inst2 h i x) ⋏
      integralRect p (inst2 E i x) (inst2 h i x) m := by
  ipra_elim a at i with [hi] using [integralInputs,subst_inst2,subst_integralRect]

theorem integral_combine (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralInputs p h w E s m x) :
    Γ ⊢[PRAAx] integralRect p (combine h w E s m x) s m := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,a] using
    [subst_combine,subst_integralInputs,subst_prime,subst_cell,subst_integral]
  have b := integralInputs_at a hi
  refine integral_congr (.eqRefl _) (combine_at h w E _ hi hj).eqSymm ?_
  exact integralRect_at (integralRect_matMul _ _ _ _ _ _ hp b.andE₁ b.andE₂)
    (zero_lt_succ zero) hj

theorem integral_synthesis (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralInputs p h w E s m x) :
    Γ ⊢[PRAAx] integralRect p (synthesis h w E s m x) m s :=
  integralRect_transpose _ _ _ _ (integral_combine hp a)

theorem adjoint_factor (H : PTm n) (w : PTm 2)
    (e : Γ ⊢[PRAAx] factors h E F s m x (matMul G V m m k) k d L) :
    let B := synthesis h w E s m x
    Γ ⊢[PRAAx] matEq (adjointImage G H B V m s k)
      (matMul (ratInv H s) (matMul (combine h w F s d x) L s d k) s s k) s k := by
  intro B
  unfold adjointImage rectMetricAdjoint B synthesis
  ipra_mat_mul [transpose_transpose (combine h w E s m x) s m, combine_factor w e]

theorem normalized_image
    (e : Γ ⊢[PRAAx] factors h E F s m x (matMul G V m m k) k d L)
    (a : Γ ⊢[PRAAx] matEq (matMul C (matMul (ratInv H s) (combine h w F s d x) s s d)
      t s d) K t d) :
    let B := synthesis h w E s m x
    Γ ⊢[PRAAx] matEq (matMul C (adjointImage G H B V m s k) t s k)
      (matMul K L t d k) t k := by
  intro B
  ipra_mat_mul [adjoint_factor H w e, a]

theorem pairing_nonzero
    (e : Γ ⊢[PRAAx] factors h E F s m x (matMul G V m m k) k d L)
    (a : Γ ⊢[PRAAx] matEq (matMul C (matMul (ratInv H s) (combine h w F s d x) s s d)
      t s d) K t d)
    (rank : Γ ⊢[PRAAx] fullColumns (matMul K L t d k) t k)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (pos : Γ ⊢[PRAAx] positivePivots H s) (hc : Γ ⊢[PRAAx] nonzero c) :
    let U := scaleMat c (energy G H (synthesis h w E s m x) m s) m m
    Γ ⊢[PRAAx] nonzero (determinant (pairing G V U m k) k) :=
  energy_pairing_nonzero gs hs pos hc
    (full_of_recovery rank (matEq_symm (normalized_image e a)))

#print axioms integralInputs_at
#print axioms integral_combine
#print axioms integral_synthesis
#print axioms adjoint_factor
#print axioms normalized_image
#print axioms pairing_nonzero

end LeanProofs.IPRA.Analysis.RationalRowProducts
