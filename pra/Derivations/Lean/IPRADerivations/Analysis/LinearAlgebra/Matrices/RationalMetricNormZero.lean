import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero

/-! # Vanishing on an orthogonal summand

For a positive rational metric, the trace of A* A against an
orthogonal projector E is zero exactly when A vanishes on its
image. The calculation works for rectangular A. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalArgmin (rationalLE rationalLE_congr eq_le)
open RationalBlockTriangular (zeroMat)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_mul_cyclic matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A E m s : PTm n}

theorem zero_of_metric_norm
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq G H A m s) scalarZero) :
    Γ ⊢[PRAAx] matEq A (zeroMat m s) m s := by
  let U := rectMetricAdjoint (identityMat m) (identityMat s) A m s
  have e := rectMetricAdjoint_invol H G U s m hs (symmetric_positive_nonzero H s hs hp)
    gs (symmetric_positive_nonzero G m gs gp)
  have z := hsInner_zero_of_norm (rectMetricAdjoint H G U s m) gs gp hs hp h
  exact zero_of_hsNormSq (rationalLE_congr
    (matTrace_congr_matEq (matMul_congr_left A s m s e)) (.eqRefl _) (eq_le z))

theorem norm_on_projector (G A m : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (he : Γ ⊢[PRAAx] orthProjector H E s) :
    Γ ⊢[PRAAx] hsNormSq G H (matMul A E m s s) m s ≐
      matTrace (matMul (matMul (rectMetricAdjoint G H A m s) A s m s) E s s s) s := by
  have nz := symmetric_positive_nonzero H s hs hp
  have adj := rectMetricAdjoint_eq_of_pair (A := E) (U := E) nz he.andE₂
  let V := matMul (rectMetricAdjoint G H A m s) (matMul A E m s s) s m s
  have left : Γ ⊢[PRAAx] hsNormSq G H (matMul A E m s s) m s ≐ matTrace (matMul E V s s s) s := by
    unfold hsNormSq hsInner V
    apply matTrace_congr_matEq
    ipra_mat_mul [rectMetricAdjoint_mul G H H A E m s s nz, adj]
  refine left.eqTrans ((matTrace_mul_cyclic E V s s).eqTrans (matTrace_congr_matEq ?_))
  unfold V
  ipra_mat_mul [he.andE₁]

theorem zero_on_projector
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (he : Γ ⊢[PRAAx] orthProjector H E s)
    (h : Γ ⊢[PRAAx] rationalLE
      (matTrace (matMul (matMul (rectMetricAdjoint G H A m s) A s m s) E s s s) s) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul A E m s s) (zeroMat m s) m s :=
  zero_of_metric_norm gs gp hs hp (rationalLE_congr (norm_on_projector G A m hs hp he).eqSymm
    (.eqRefl _) h)

variable {U V : PTm n}

/-- Two operators agree on the summand. If the first is self-adjoint,
the trace of their product on this summand detects its vanishing. -/
theorem zero_of_agreement
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (he : Γ ⊢[PRAAx] orthProjector H E m) (hu : Γ ⊢[PRAAx] selfAdjoint H U m)
    (eq : Γ ⊢[PRAAx] matEq (matMul U E m m m) (matMul V E m m m) m m)
    (h : Γ ⊢[PRAAx] rationalLE (matTrace (matMul (matMul U V m m m) E m m m) m) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul U E m m m) (zeroMat m m) m m := by
  have adj := rectMetricAdjoint_eq_of_pair (A := U) (U := U) (symmetric_positive_nonzero H m hs hp) hu
  refine zero_on_projector hs hp hs hp he (rationalLE_congr (matTrace_congr_matEq ?_) (.eqRefl _) h)
  apply matEq_symm
  ipra_mat_mul [adj, eq]

#print axioms zero_of_metric_norm
#print axioms norm_on_projector
#print axioms zero_on_projector
#print axioms zero_of_agreement

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
