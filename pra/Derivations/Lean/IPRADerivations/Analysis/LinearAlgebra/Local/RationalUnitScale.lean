import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalEigenvalueCount
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # Cancel a local unit in a matrix valuation bound -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_zero_of_not_dvd)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_commutative)
open RationalFactorialIntegral (value_natCode)
open RationalLocalEigenvalueCount (atLeast_of_mul_unit)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalPrimeValuation (value subst_value nonzero subst_nonzero)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

theorem natural_unit {N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] neg (dvd p N)) :
    Γ ⊢[PRAAx] nonzero (natCode N) ⋏ ZT.eq (value p (natCode N)) (ZT.ofNat zero) := by
  have e := value_natCode p N hp hn
  have z := val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le hn) h
  exact .andI e.andE₁ (e.andE₂.eqTrans (congrAdd z (.eqRefl _)))

theorem unscale {u : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (unit : Γ ⊢[PRAAx] nonzero u ⋏ ZT.eq (value p u) (ZT.ofNat zero))
    (h : Γ ⊢[PRAAx] bound p (scaleMat u A m k) m k s) :
    Γ ⊢[PRAAx] bound p A m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,unit,h] using [subst_prime,subst_nonzero,subst_value,subst_scaleMat,
    subst_bound,subst_atLeast,subst_cell]
  refine atLeast_of_mul_unit hp unit (floor_of_equal _ _ _ _ hp ?_ (cell_bound h hi hj))
  exact rationalEq_of_eq ((multiply_commutative _ _).eqTrans (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm)

#print axioms natural_unit
#print axioms unscale

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
