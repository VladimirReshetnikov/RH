import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantUpdate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFixedSelector
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectorDeterminant
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPowerComplement

/-! # One step of an approximate Euler product

Let U send column j to the basis vector indexed by p(j). Write
L = I − u/(qv) U, with u ≤ v. The multiplier for |det S| in the
bound on |det C| for C ≈ LS is at most (1 + 1/q²)^N. If p fixes
all labels, the multiplier is exactly ((qv − u)/(qv))^N. The split
(q−1)v + (v−u) in the numerator exposes the damping loss. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalPermutationSum (boundedRange)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq rationalLE eq_le)
open RationalArithmetic (add multiply)
open RationalDivision (rationalEq_trans)
open RationalEmbeddedLength (entries)
open RationalMatrixAlgebra (matMul)
open RationalMatrixMagnitude (error)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PTm 2} {x N q u v C S B P Q : PTm n}

theorem fraction_bound (range : Γ ⊢[PRAAx] boundedRange p N x)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le one v) (hu : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (eulerFactor p N x (fraction u (q*v))) N))
      (fraction (pw (succ (q*q)) N) (pw (q*q) N)) := by
  have den := Common.one_le_mul _ _ hq hv
  refine euler_bound range hq (fraction_order zero one _ _ (le_refl one) den ?_)
    (fraction_order _ _ _ _ den hq ?_)
  · ipra_le!
  · exact le_congr (.eqRefl _) (one_mul _).eqSymm (mul_le_mul_left q hu)

theorem fixed_fraction (fixed : Γ ⊢[PRAAx] fixesAll p N x)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le one v) (hu : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (eulerFactor p N x (fraction u (q*v))) N))
      (fraction (pw (pred q*v + monus v u) N) (pw (q*v) N)) := by
  have den := Common.one_le_mul _ _ hq hv
  refine rationalEq_trans (abs_congr (fixed_determinant _ fixed))
    (RationalPowerComplement.absolute_power N den (fraction_represents u _ den) ?_)
  ipra_lc 𝔞 v * natEq (Common.pos_of_one_le hq) + natEq (eq_add_of_le hu)

def approximation (L S C N B P Q : PTm n) :=
  le one Q ⋏ entries C N N B ⋏ entries (matMul L S N N N) N N B ⋏
    error C (matMul L S N N N) N N (fraction P Q)

ipra_subst approximation [RationalEmbeddedLength.subst_entries,RationalMatrixAlgebra.subst_matMul,
  RationalMatrixMagnitude.subst_error,GaussianEuclideanDistanceName.subst_fraction]

theorem update_bound (range : Γ ⊢[PRAAx] boundedRange p N x)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le one v) (hu : Γ ⊢[PRAAx] le u v)
    (h : Γ ⊢[PRAAx] approximation (eulerFactor p N x (fraction u (q*v))) S C N B P Q) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant C N))
      (add (multiply (fraction (pw (succ (q*q)) N) (pw (q*q) N)) (scalarAbs (determinant S N)))
        (fraction (sensitivity N B * P) Q)) :=
  RationalDeterminantVariation.update h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂ (fraction_bound range hq hv hu)

theorem update_fixed (fixed : Γ ⊢[PRAAx] fixesAll p N x)
    (hq : Γ ⊢[PRAAx] le one q) (hv : Γ ⊢[PRAAx] le one v) (hu : Γ ⊢[PRAAx] le u v)
    (h : Γ ⊢[PRAAx] approximation (eulerFactor p N x (fraction u (q*v))) S C N B P Q) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant C N))
      (add (multiply (fraction (pw (pred q*v + monus v u) N) (pw (q*v) N)) (scalarAbs (determinant S N)))
        (fraction (sensitivity N B * P) Q)) :=
  RationalDeterminantVariation.update h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂ (eq_le (fixed_fraction fixed hq hv hu))

#print axioms fraction_bound
#print axioms fixed_fraction
#print axioms update_bound
#print axioms update_fixed

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
