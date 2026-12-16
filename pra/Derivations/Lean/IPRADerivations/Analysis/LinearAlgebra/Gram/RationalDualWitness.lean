import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorDual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualInverse

/-! # Bounded Gram witnesses for the inverse metric

A scaled inverse given by a Gram matrix certifies positivity.
Bounding the column norms of its frame by the scale also bounds
the diagonal of the actual inverse. Both properties survive
tensor products without constructing any rational inverse entries. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open RationalBorderScale (border subst_border)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T S X Y m p k q N M : PTm n}

def dualWitness (T X m p N : PTm n) :=
  let W := metricGram (identityMat p) X p m
  le one N ⋏ matEq (matMul T W m m m) (border N m) m m ⋏ diagLe W (border N m) m

ipra_subst dualWitness [subst_matEq,subst_matMul,subst_border,subst_metricGram,
  subst_identityMat,subst_diagLe]

theorem dual_bounds (st : Γ ⊢[PRAAx] symmetric T m)
    (w : Γ ⊢[PRAAx] dualWitness T X m p N) :
    Γ ⊢[PRAAx] positivePivots T m ⋏ diagLe (ratInv T m) (identityMat m) m := by
  have pos := dual_positive w.andE₁ st w.andE₂.andE₁
  exact .andI pos (dual_diagonal w.andE₁ (symmetric_positive_nonzero T m st pos)
    w.andE₂.andE₁ w.andE₂.andE₂)

theorem dual_tensor (a : Γ ⊢[PRAAx] dualWitness T X m p N)
    (b : Γ ⊢[PRAAx] dualWitness S Y k q M) :
    Γ ⊢[PRAAx] dualWitness (matKron T S m m k k) (matKron X Y p m q k) (m*k) (p*q) (N*M) := by
  have gram := tensor_gram (Γ := Γ) X Y p m q k
  have prod := tensor_scaled a.andE₂.andE₁ b.andE₂.andE₁
  have cap := tensor_diagonal a.andE₂.andE₂ b.andE₂.andE₂
  exact .andI (Common.one_le_mul _ _ a.andE₁ b.andE₁)
    (.andI (matEq_trans (matMul_congr_right _ _ _ _ gram) prod)
      (diagLe_congr (matEq_symm gram) (matEq_refl _ _ _) cap))

theorem dual_congr (eq : Γ ⊢[PRAAx] matEq T S m m)
    (a : Γ ⊢[PRAAx] dualWitness T X m p N) :
    Γ ⊢[PRAAx] dualWitness S X m p N :=
  .andI a.andE₁ (.andI (matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm eq))
    a.andE₂.andE₁) a.andE₂.andE₂)

#print axioms dual_bounds
#print axioms dual_tensor
#print axioms dual_congr

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
