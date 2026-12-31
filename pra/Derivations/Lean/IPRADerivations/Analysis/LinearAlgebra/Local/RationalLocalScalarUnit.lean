import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalEigenvalueCount
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Natural scalar units on a local lattice -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalEigenvalueCount

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd wellFormedRect_matAdd)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (reciprocal reciprocal_guard)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat integralRect_scaleMat wellFormedRect_scaleMat
  scaleMat_mul_left scaleMat_mul_right matEq_scaleMat_reciprocal)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (value_reciprocal zle_congr zle_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_reciprocal_of_unit {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] integral p (reciprocal x) := by
  have v := value_reciprocal p x hp hx.andE₁
  have e : Γ ⊢[PRAAx] ZT.eq (value p (reciprocal x)) (ZT.ofNat zero) := by
    ipra_zlc v.andE₂ - hx.andE₂
  exact integral_of_nonnegative p _ hp (reciprocal_guard x)
    (.impI (zle_congr (.eqRefl _) e.eqSymm (zle_refl (ZT.ofNat zero))).wk)

theorem unimodular_scalar (m : PTm n) {p u : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h1 : Γ ⊢[PRAAx] le one u) (hu : Γ ⊢[PRAAx] lt u p) :
    Γ ⊢[PRAAx] unimodular p (scaleMat (scalarOfNat u) (identityMat m) m m)
      (scaleMat (reciprocal (scalarOfNat u)) (identityMat m) m m) m := by
  have h := scalarOfNat_unit p u hp h1 hu
  have i := integralRect_identityMat p m hp
  let A := scaleMat (scalarOfNat u) (identityMat m) m m
  refine ipra_and [integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat p u hp) i,
    integralRect_scaleMat _ _ _ _ _ hp (integral_reciprocal_of_unit hp h) i, ?_, ?_]
  · exact matEq_trans (scaleMat_mul_left _ A _ m m m)
      (matEq_symm (matEq_scaleMat_reciprocal h.andE₁ (matEq_symm (matMul_id_right A m m))))
  · exact matEq_trans (scaleMat_mul_right _ _ A m m m)
      (matEq_symm (matEq_scaleMat_reciprocal h.andE₁ (matEq_symm (matMul_id_left A m m))))

theorem unimodular_double (m : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] lt two p) :
    Γ ⊢[PRAAx] unimodular p (matAdd (identityMat m) (identityMat m) m m)
      (scaleMat (reciprocal (scalarOfNat two)) (identityMat m) m m) m :=
  unimodular_congr p _ _ _ _ m hp (wellFormedRect_matAdd _ _ _ _)
    (wellFormedRect_scaleMat _ _ _ _) (RationalNaturalScaling.scale_two (identityMat m) m m)
    (matEq_refl _ _ _) (unimodular_scalar m hp Common.one_le_two ht)

#print axioms integral_reciprocal_of_unit
#print axioms unimodular_scalar
#print axioms unimodular_double

end LeanProofs.IPRA.Analysis.RationalLocalEigenvalueCount
