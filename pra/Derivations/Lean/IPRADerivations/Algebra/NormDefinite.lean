import IPRADerivations.Algebra.NormPositive
import IPRADerivations.Algebra.TraceFormExact
import IPRADerivations.Probability.ExpectationCorollaries

/-!
# The norm form of the order of an imaginary quadratic field vanishes only at zero

For the order `ω² − ω + D = 0` with `D = D' + 1 ≥ 1` and `N(re + im · ω) = re² + re · im + D · im²`:

* `sq_eq_zero`: a natural term with `x · x = 0` is `0` (by cases `x = 0` or `x` a successor);
* `zero_of_ad_zero`: an integer term whose absolute value `|u⁺ − u⁻|` is `0` is `0`;
* `norm_eq_zero`: if `N(z) = 0` then `z = 0`.

With `Algebra/NormPositive.norm_nonneg` the norm form is positive definite: `N(z) ≥ 0`, with equality
only at `z = 0`. This is the rank-one case of the definiteness of the Hermitian lattices of the
proof plan.

`norm_eq_zero` reads the natural-number equation `|2 re + im|² + (4D' + 3) · |im|² = 0` off
`4 N(z) = (2 re + im)² + (4D' + 3) · im²`: both summands vanish, so `im = 0` and `2 re + im = 0`, and
the factor `2` is cancelled with `TraceFormExact.cancel_nat`.
-/

namespace LeanProofs.IPRA.Algebra.NormDefinite

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.TraceFormExact (cancel_nat)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.ExpectationCorollaries (ad_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A natural term whose square is zero is zero. -/
theorem sq_eq_zero {x : PTm n} (h : Γ ⊢[PRAAx] x * x ≐ zero) : Γ ⊢[PRAAx] x ≐ zero := by
  refine .orE (zero_or_succ x) Prf.hyp0 ?_
  have e : (x ≐ succ (pred x)) :: Γ ⊢[PRAAx] succ (pred x * x + pred x) ≐ zero := by
    refine withEq h.wk fun f₁ =>
      withEq (Prf.hyp0 : (x ≐ succ (pred x)) :: Γ ⊢[PRAAx] x ≐ succ (pred x)) fun f₂ => ?_
    ipra_lc f₁ - (Groth.ι (Q.mk ((x ≐ succ (pred x)) :: Γ) x) + 1) * f₂
  exact succ_ne_zero' _ e

/-- An integer term whose absolute value is zero is zero. -/
theorem zero_of_ad_zero {u : ZT n} (h : Γ ⊢[PRAAx] ad u.pos u.neg ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq u (ZT.natLit 0) := by
  have e := ad_zero h
  have e' : Γ ⊢[PRAAx] u.pos + zero ≐ num 0 + u.neg := by
    ipra_lc natEq e
  exact e'

/-- **The norm form is definite**: `N(z) = 0` only for `z = 0`. -/
theorem norm_eq_zero (D' : PTm n) (z : QT n)
    (h : Γ ⊢[PRAAx] ZT.eq (norm (cmA D') cmB z) (ZT.natLit 0)) :
    Γ ⊢[PRAAx] QT.eqFm z QT.zero := by
  have nat0 : Γ ⊢[PRAAx]
      ad (ZT.natLit 2 * z.re + z.im).pos (ZT.natLit 2 * z.re + z.im).neg *
          ad (ZT.natLit 2 * z.re + z.im).pos (ZT.natLit 2 * z.re + z.im).neg +
        succ (num 4 * D' + num 2) * (ad z.im.pos z.im.neg * ad z.im.pos z.im.neg) ≐ zero := by
    ipra_lc -sq_nat (Γ := Γ) (ZT.natLit 2 * z.re + z.im) -
      (4 * Groth.ι (Q.mk Γ D') + 3) * sq_nat (Γ := Γ) z.im -
      ZT.toZ_eq (four_norm (Γ := Γ) D' z) + 4 * ZT.toZ_eq h
  have hu := zero_of_ad_zero (sq_eq_zero (Common.add_eq_zero_left nat0))
  have hv1 : Γ ⊢[PRAAx] ad z.im.pos z.im.neg * ad z.im.pos z.im.neg ≐ zero :=
    mul_eq_cancel_at (d := succ (num 4 * D' + num 2)) (c := num 4 * D' + num 2) (.eqRefl _)
      ((Common.add_eq_zero_right nat0).eqTrans (mul_zero _).eqSymm)
  have him := zero_of_ad_zero (sq_eq_zero hv1)
  have hre2 : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (num 2) * z.re) (ZT.ofNat (num 2) * ZT.natLit 0) := by
    ipra_lc ZT.toZ_eq hu - ZT.toZ_eq him
  exact .andI (cancel_nat (c := num 2) (d := num 1) (by ipra_ring) hre2) him

#print axioms sq_eq_zero
#print axioms norm_eq_zero

end LeanProofs.IPRA.Algebra.NormDefinite
