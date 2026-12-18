import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGauge
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeDeterminant

/-!
# Determinants in the primitive cyclotomic degree

An action of exact order p^(h+1) satisfying the cyclotomic relation
on (p−1)p^h dimensions has vₚ(det(I−U))=1. On integral matrices
commuting with I−U the finite lattice gauge is therefore precisely
the determinant valuation divided by the dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalCyclicAction (commutes difference)
open RationalDivision (rationalEq_refl)
open RationalLatticeDivisibility (power_basis depth_mono power_first scalar gauge_determinant)
open RationalLocalExceptional (natVal)
open RationalLocalInversion (localSmithInv scaleMat_mul_right scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalLocalModuleLength (isModLattice subModLattice_congr_matEq pPow)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m h X : PTm n}

theorem difference_lattice (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h) :
    Γ ⊢[PRAAx] isModLattice p (difference U m) m one := by
  have a := valid_of_action hp t
  have b := a.andE₂.andE₂.andE₁
  have f := (power_basis one hp b).andE₁
  have e := subModLattice_congr_matEq hp f.andE₁ f.andE₂ b.andE₁ b.andE₂
    (matEq_refl (scalar p m) m m) (power_first _ _)
    (depth_mono hp b (prime_depth hp t) a.andE₂.andE₁)
  refine .andI b.andE₁ (.andI b.andE₂ (integralRect_congr_matEq _ _ _ _ _ hp
    (wellFormedRect_scaleMat _ _ _ _) (matEq_symm ?_) e))
  exact matEq_trans (scaleMat_mul_right (pPow p one) (identityMat m)
    (localSmithInv p (difference U m) m) m m m)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _))

theorem difference_valuation (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p h) :
    Γ ⊢[PRAAx] ZT.eq (value p (determinant (difference U m) m)) (ZT.ofNat one) := by
  have e := (radius hp t).andE₂
  have hd := (valid_of_action hp t).andE₂.andE₁
  refine zle_antisymm (PolynomialBisection.zle_scale_cancel hd ?_)
    (PolynomialBisection.zle_scale_cancel hd ?_)
  · ipra_zle sl (le_refl zero) with -ZT.toZ_eq e - natEq dim
  · ipra_zle sl (le_refl zero) with ZT.toZ_eq e + natEq dim

theorem localValue_determinant (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p h) (c : Γ ⊢[PRAAx] commutes X (difference U m) m)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (f : Γ ⊢[PRAAx] valIsFin (localValue p U m h X)) :
    Γ ⊢[PRAAx] nonzero (determinant X m) ⋏
      valEq (localValue p U m h X) (valFin (natVal p (determinant X m)) m) := by
  have g := gauge_determinant (valid_of_action hp t) (difference_lattice hp t)
    (difference_valuation hp t dim) c x f
  refine .andI g.andE₁ (valEq_trans g.andE₂ (valEq_of_eq ?_))
  ipra_rw [dim.eqSymm] using [subst_valFin]

#print axioms difference_lattice
#print axioms difference_valuation
#print axioms localValue_determinant

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
