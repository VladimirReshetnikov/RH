import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelfAdjointPowers

/-! # Metric adjoint pairs, powers, commutation, and traces

For a rational metric `G` and square `m × m` matrices `U, V`, the predicate
`isAdjointPair G U V m` states `G V = Uᵀ G`, matching `rectMetricAdjoint_pair`
and `rectMetricAdjoint_eq_of_pair` in `RationalMatrixTraceAndProjectors`.

This file proves closure under congruence, symmetry (`symmetric G m`),
multiplication (in reverse order), scalar dilation, and matrix powers, together
with:
* `commutes_of_adjointPair`: if `X` is `G`-self-adjoint and `U` commutes with
  `X`, then its `G`-adjoint `V` also commutes with `X`;
* `matTrace_of_adjointPair`: `matTrace V m ≐ matTrace U m` for any nonsingular
  metric `G`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCyclicAction (power subst_power power_zero power_succ commute_power commutes)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
  (matTrace matTrace_congr_matEq matTrace_mul_cyclic matTrace_transpose metricAdjoint
   transpose_scaleMat)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U V U₁ V₁ U₂ V₂ U' V' X s m : PTm n}

/-- Predicate stating that `V` is a `G`-metric adjoint of `U`: `G V = Uᵀ G`. -/
def isAdjointPair (G U V m : PTm n) : Fm PTm n :=
  matEq (matMul G V m m m) (matMul (transpose U m m) G m m m) m m

ipra_subst isAdjointPair [subst_matEq, subst_matMul, subst_transpose]

theorem isAdjointPair_congr (hu : Γ ⊢[PRAAx] matEq U U' m m) (hv : Γ ⊢[PRAAx] matEq V V' m m)
    (h : Γ ⊢[PRAAx] isAdjointPair G U V m) :
    Γ ⊢[PRAAx] isAdjointPair G U' V' m :=
  ipra_chain matEq_trans
    [matMul_congr_right G m m m (matEq_symm hv), h,
     matMul_congr_left G m m m (transpose_congr_matEq hu)]

theorem isAdjointPair_of_selfAdjoint (h : Γ ⊢[PRAAx] selfAdjoint G X m) :
    Γ ⊢[PRAAx] isAdjointPair G X X m := h

theorem isAdjointPair_flip (hG : Γ ⊢[PRAAx] symmetric G m)
    (h : Γ ⊢[PRAAx] isAdjointPair G U V m) :
    Γ ⊢[PRAAx] isAdjointPair G V U m :=
  adjoint_pair_flip hG hG h

theorem isAdjointPair_mul (h₁ : Γ ⊢[PRAAx] isAdjointPair G U₁ V₁ m)
    (h₂ : Γ ⊢[PRAAx] isAdjointPair G U₂ V₂ m) :
    Γ ⊢[PRAAx] isAdjointPair G (matMul U₁ U₂ m m m) (matMul V₂ V₁ m m m) m :=
  adjoint_pair_mul h₁ h₂

theorem isAdjointPair_scale (s : PTm n) (h : Γ ⊢[PRAAx] isAdjointPair G U V m) :
    Γ ⊢[PRAAx] isAdjointPair G (scaleMat s U m m) (scaleMat s V m m) m :=
  ipra_chain matEq_trans
    [scaleMat_mul_left s G V m m m,
     scaleMat_congr_matEq (rationalEq_refl s) h,
     matEq_symm (scaleMat_mul_right s (transpose U m m) G m m m),
     matEq_symm (matMul_congr_left G m m m (transpose_scaleMat s U m m))]

theorem isAdjointPair_power (j : PTm n) (h : Γ ⊢[PRAAx] isAdjointPair G U V m) :
    Γ ⊢[PRAAx] isAdjointPair G (power U m j) (power V m j) m := by
  ipra_binduct j using [subst_isAdjointPair, subst_power]
  · ipra_rw [power_zero, power_zero] using [subst_isAdjointPair]
    exact selfAdjoint_id _ _
  · ipra_step [ih] with [h] using [subst_isAdjointPair, subst_power]
    ipra_rw [power_succ, power_succ] using [subst_isAdjointPair]
    exact isAdjointPair_congr (matEq_refl _ _ _)
      (matEq_symm (commute_power (var 0)
        (matEq_refl (matMul (Syn.shift V) (Syn.shift V) (Syn.shift m) (Syn.shift m) (Syn.shift m))
          (Syn.shift m) (Syn.shift m))))
      (isAdjointPair_mul h ih)

theorem commutes_of_adjointPair (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hX : Γ ⊢[PRAAx] selfAdjoint G X m) (hadj : Γ ⊢[PRAAx] isAdjointPair G U V m)
    (hcomm : Γ ⊢[PRAAx] commutes U X m) :
    Γ ⊢[PRAAx] commutes V X m := by
  have scaled : Γ ⊢[PRAAx] matEq (matMul G (matMul V X m m m) m m m)
      (matMul G (matMul X V m m m) m m m) m m :=
    ipra_chain matEq_trans
      [matEq_symm (matMul_assoc G V X m m m m),
       matMul_congr_left X m m m hadj,
       matMul_assoc (transpose U m m) G X m m m m,
       matMul_congr_right (transpose U m m) m m m hX,
       matEq_symm (matMul_assoc (transpose U m m) (transpose X m m) G m m m m),
       matMul_congr_left G m m m (matEq_symm (transpose_matMul X U m m m)),
       matMul_congr_left G m m m (transpose_congr_matEq (matEq_symm hcomm)),
       matMul_congr_left G m m m (transpose_matMul U X m m m),
       matMul_assoc (transpose X m m) (transpose U m m) G m m m m,
       matMul_congr_right (transpose X m m) m m m (matEq_symm hadj),
       matEq_symm (matMul_assoc (transpose X m m) G V m m m m),
       matMul_congr_left V m m m (matEq_symm hX),
       matMul_assoc G X V m m m m]
  exact ipra_chain matEq_trans
    [matEq_symm (matMul_id_left (matMul V X m m m) m m),
     matEq_symm (matMul_congr_left _ m m m (ratInv_mul_left G m hGnz)),
     matMul_assoc (ratInv G m) G (matMul V X m m m) m m m m,
     matMul_congr_right (ratInv G m) m m m scaled,
     matEq_symm (matMul_assoc (ratInv G m) G (matMul X V m m m) m m m m),
     matMul_congr_left _ m m m (ratInv_mul_left G m hGnz),
     matMul_id_left (matMul X V m m m) m m]

theorem matTrace_of_adjointPair (hGnz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hadj : Γ ⊢[PRAAx] isAdjointPair G U V m) :
    Γ ⊢[PRAAx] matTrace V m ≐ matTrace U m := by
  have eq : Γ ⊢[PRAAx] matEq (metricAdjoint G U m) V m m :=
    rectMetricAdjoint_eq_of_pair (G₁ := G) (G₂ := G) (A := U) (U := V) (M := m) (N := m) hGnz hadj
  refine (matTrace_congr_matEq (matEq_symm eq)).eqTrans ?_
  unfold metricAdjoint
  refine (matTrace_mul_cyclic (matMul (ratInv G m) (transpose U m m) m m m) G m m).eqTrans ?_
  refine (matTrace_congr_matEq ?_).eqTrans (matTrace_transpose U m)
  exact ipra_chain matEq_trans
    [matEq_symm (matMul_assoc G (ratInv G m) (transpose U m m) m m m m),
     matMul_congr_left (transpose U m m) m m m (ratInv_mul_right G m hGnz),
     matMul_id_left (transpose U m m) m m]

#print axioms isAdjointPair_congr
#print axioms isAdjointPair_of_selfAdjoint
#print axioms isAdjointPair_flip
#print axioms isAdjointPair_mul
#print axioms isAdjointPair_scale
#print axioms isAdjointPair_power
#print axioms commutes_of_adjointPair
#print axioms matTrace_of_adjointPair

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
