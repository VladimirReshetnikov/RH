import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # The Hilbert–Schmidt cost of a projected isometry

An orthogonal projector has squared norm equal to its trace.
Scaling the isometry therefore charges only the projected dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalNonnegativeFiniteSums (product_nonnegative)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg sq_nonneg)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {H U Q m r c D R : PTm n}

theorem hsNormSq_projector
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (right : Γ ⊢[PRAAx] orthProjector H Q m) :
    Γ ⊢[PRAAx] hsNormSq H H Q m m ≐ matTrace Q m :=
  (matTrace_selfAdjoint_sq_eq_hsNormSq H Q m
    (symmetric_positive_nonzero H m sh ph) right.andE₂).eqSymm.eqTrans
      (matTrace_congr_matEq right.andE₁)

theorem hsNormSq_scale_at (c : PTm n) {G A k t : PTm n}
    (h : Γ ⊢[PRAAx] hsNormSq G H A m k ≐ t) :
    Γ ⊢[PRAAx] hsNormSq G H (scaleMat c A m k) m k ≐ multiply (multiply c c) t := by
  have inner := (hsInner_scale_right (Γ := Γ) G H c A A m k).eqTrans
    (multiply_congr (.eqRefl _) h)
  exact (hsInner_scale_left G H c A _ m k).eqTrans
    ((multiply_congr (.eqRefl _) inner).eqTrans (multiply_associative _ _ _).eqSymm)

theorem hsNormSq_scale_bound {G A k : PTm n}
    (h : Γ ⊢[PRAAx] hsNormSq G H A m k ≐ natCode r)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply c c)) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (scaleMat c A m k) m k))
      (natCode (R*r)) := by
  have nn := product_nonnegative _ _ (natCode_nonneg_rat (Γ := Γ) D) (sq_nonneg c)
  exact rationalLE_congr ((multiply_associative _ _ _).eqTrans
      (multiply_congr (.eqRefl _) (hsNormSq_scale_at c h).eqSymm))
    (natCode_multiply R r) (rationalLE_mul_nonneg nn (natCode_nonneg_rat r) bound (reflexive _))

theorem projected_term
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry H U m) (right : Γ ⊢[PRAAx] orthProjector H Q m)
    (trace : Γ ⊢[PRAAx] matTrace Q m ≐ natCode r)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply c c)) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (natCode D) (hsNormSq H H (matMul (scaleMat c U m m) Q m m m) m m))
      (natCode (R*r)) := by
  have norm := (hsNormSq_unitary_left H H U Q m m iso).eqTrans
    ((hsNormSq_projector sh ph right).eqTrans trace)
  have scale := hsNormSq_congr_matEq (G₁ := H) (G₂ := H) (Γ := Γ) (scaleMat_mul_right c U Q m m m)
  exact rationalLE_congr (multiply_congr (.eqRefl _) scale.eqSymm) (.eqRefl _)
    (hsNormSq_scale_bound norm bound)

#print axioms hsNormSq_projector
#print axioms hsNormSq_scale_bound
#print axioms projected_term

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
