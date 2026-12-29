import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeProductFloor
import IPRADerivations.Core.OrderTactics

/-! # Cancelling a factor detected at finite precision

A factor visible modulo `p^N` costs at most `N` digits of precision.
The other factor can be zero and neither rational code needs an
integrality hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_zero_of_zabs_eq_zero)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalPrimeValuation (nonzero value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c y N k : PTm n}

theorem visible_bound {s : ZT n} (miss : Γ ⊢[PRAAx] neg (atLeast p s c)) :
    Γ ⊢[PRAAx] nonzero c ⋏ zle (value p c) s := by
  refine .andI ?_ (.orE (zle_total (value p c) s) Prf.hyp0 ?_)
  · refine OrderTactics.one_le_of_ne_zero (.impI (miss.wk.impE ?_))
    exact atLeast_of_rationalEq_zero p c s (rationalEq_zero_of_zabs_eq_zero Prf.hyp0)
  · exact .botE _ (miss.wk.impE (.impI Prf.hyp1))

theorem atLeast_cancel_visible_left (hp : Γ ⊢[PRAAx] prime p)
    (miss : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat N) c))
    (h : Γ ⊢[PRAAx] atLeast p (ZT.ofNat (N+k)) (multiply c y)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) y := by
  have b := visible_bound miss
  refine atLeast_cancel_factor hp b.andE₁ (atLeast_mono ?_ h)
  ipra_zle zsl b.andE₂

theorem atLeast_cancel_visible_right (hp : Γ ⊢[PRAAx] prime p)
    (miss : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat N) c))
    (h : Γ ⊢[PRAAx] atLeast p (ZT.ofNat (N+k)) (multiply y c)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) y :=
  atLeast_cancel_visible_left hp miss
    (floor_of_equal p _ _ _ hp (rationalEq_of_eq (multiply_commutative c y)) h)

#print axioms visible_bound
#print axioms atLeast_cancel_visible_left
#print axioms atLeast_cancel_visible_right

end LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder
