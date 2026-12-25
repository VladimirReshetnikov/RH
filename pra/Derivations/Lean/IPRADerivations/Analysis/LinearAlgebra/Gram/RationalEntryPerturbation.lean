import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntrySum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Entry bounds for perturbations of scaled rational matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open LeanProofs.IPRA.IntOrder (zabs_ofNat)
open GaussianRationalReciprocal (bound_congr)
open RationalActionScale (entries_scale)
open RationalGaussianEmbedding (exact_bound)
open RationalMatrixAlgebra (matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub matSub_sub_cancel)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y U m k A B Q c : PTm n}

theorem entries_sub (a : Γ ⊢[PRAAx] entries X m k A) (b : Γ ⊢[PRAAx] entries Y m k B) :
    Γ ⊢[PRAAx] entries (matSub X Y m k) m k (A+B) :=
  entries_add a (entries_neg b)

theorem entries_scale_nat (Q : PTm n) (a : Γ ⊢[PRAAx] entries X m k A) :
    Γ ⊢[PRAAx] entries (scaleMat (natCode Q) X m k) m k (Q*A) :=
  entries_scale (bound_congr (.eqRefl _) (zabs_ofNat Q) (.eqRefl _)
    (exact_bound (le_refl one) (natCode_represents Q))) a

/-- Keep the scale outside the bound even when the absolute error is fixed. -/
theorem entries_perturb (hq : Γ ⊢[PRAAx] le one Q) (a : Γ ⊢[PRAAx] entries X m k A)
    (err : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) X m k) U m k) m k c) :
    Γ ⊢[PRAAx] entries U m k (Q*(A+c)) := by
  have b := entries_sub (entries_scale_nat Q a) err
  refine entries_mono (entries_congr (matEq_symm (matSub_sub_cancel _ _ _ _)) b) ?_
  exact le_congr (.eqRefl _) (mul_add Q A c).eqSymm
    (add_le_add_left (Q*A) (le_congr (one_mul c) (.eqRefl _) (mul_le_mul_right c hq)))

#print axioms entries_sub
#print axioms entries_scale_nat
#print axioms entries_perturb

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
