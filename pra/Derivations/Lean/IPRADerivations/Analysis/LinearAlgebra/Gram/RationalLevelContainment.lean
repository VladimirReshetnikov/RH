import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelIndex

/-! # A level bound from containment of column families

An integral change with nonzero determinant increases the absolute Gram
determinant by a factor of at least one. Thus a bound for F S = W T
also bounds W, with no cost from T. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalMatrixAlgebra (matEq matMul matEq_refl matEq_symm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem descend {u v x y j a c : PTm n}
    (hu : Γ ⊢[PRAAx] le one u) (hj : Γ ⊢[PRAAx] le one j)
    (eq : Γ ⊢[PRAAx] x*v ≐ j*j*y*u) (bound : Γ ⊢[PRAAx] le (a*x) (c*u)) :
    Γ ⊢[PRAAx] le (a*y) (c*v) := by
  have step : Γ ⊢[PRAAx] le (y*u) (x*v) :=
    le_congr (one_mul _) ((mul_assoc _ _ _).eqSymm.eqTrans eq.eqSymm)
      (mul_le_mul_right (y*u) (Common.one_le_mul j j hj hj))
  apply Common.mul_cancel_le hu
  ipra_le 𝔞 a * sl step + 𝔞 v * sl bound

theorem level_containment (H F W S T b p t d g : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul F S b p p) (matMul W T b p p) b p)
    (it : Γ ⊢[PRAAx] integerMatrix T p)
    (nt : Γ ⊢[PRAAx] nonzero (determinant T p))
    (int : Γ ⊢[PRAAx] integerMatrix S p)
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant S p)) g)
    (base : Γ ⊢[PRAAx] le (pw t two*magnitude (disc H F b p))
      (pw d two*denominatorOf (disc H F b p))) :
    Γ ⊢[PRAAx] le (pw t two*magnitude (disc H W b p))
      (pw (g*d) two*denominatorOf (disc H W b p)) := by
  let Z := matMul W T b p p
  have bound := level_index H F Z S b p t d g (matEq_symm eq) int cap base
  exact descend (denominator_positive (disc H Z b p)) nt
    (change H W Z T b p (matEq_refl Z b p) it) bound

#print axioms level_containment

end LeanProofs.IPRA.Analysis.RationalCommonIndex
