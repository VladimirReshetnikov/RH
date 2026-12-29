import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! # Valuation bounds for differences of rational numbers

Bounds on two consecutive differences combine at any signed precision.
Equal residues give such a bound at the precision of the residue. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalAlgebra (add_associative add_congr)
open RationalArithmetic (negative)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalDivision (add_recode_left add_subtract_cancel rationalEq_of_eq subtract)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem atLeast_of_sDivisible {p k x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] sDivisible p k x) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) x := by
  have den := denominator_valuation_zero p x hp h.andE₁
  unfold atLeast
  ipra_enter [nz] with [hp,h,den]
  have bound := Valuation.exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le nz) h.andE₂
  exact le_congr ((congrAdd (.eqRefl _) den).eqTrans (add_zero _)).eqSymm
    (add_zero _).eqSymm bound

variable {p s x y z : PTm n}

theorem subtract_trans_at {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] atLeast p k (subtract x y))
    (g : Γ ⊢[PRAAx] atLeast p k (subtract y z)) :
    Γ ⊢[PRAAx] atLeast p k (subtract x z) := by
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq ?_) (atLeast_add hp h g)
  exact ipra_chain [← add_recode_left x (negative z),
    ← add_congr (add_subtract_cancel x y) (.eqRefl (negative z)),
    add_associative (subtract x y) y (negative z)]

theorem subtract_of_residue_eq (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integral p x) (iy : Γ ⊢[PRAAx] integral p y)
    (eq : Γ ⊢[PRAAx] scalarResidue p s x ≐ scalarResidue p s y) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat s) (subtract x y) :=
  atLeast_of_sDivisible hp (agreement_of_scalar_residue_eq hp ix iy eq)

#print axioms atLeast_of_sDivisible
#print axioms subtract_trans_at
#print axioms subtract_of_residue_eq

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
