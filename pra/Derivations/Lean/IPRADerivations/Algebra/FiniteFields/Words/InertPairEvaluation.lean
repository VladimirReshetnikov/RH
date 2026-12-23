import IPRADerivations.Algebra.FiniteFields.Words.SignedSeparation
import IPRADerivations.Algebra.FiniteFields.InertScalarSquare

/-! # Separating the two roots of an inert quadratic

A fixed point of Frobenius would already solve the quadratic
over the prime field. Thus the two evaluations separate the
coefficient words at each common first coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields (inert_scalar_miss)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open OrbitRead (scan)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H δ b x A C L : PTm n}

theorem inert_distinct (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (miss : Γ ⊢[PRAAx] noRoot p δ) (sq : Γ ⊢[PRAAx] mul p d H b b ≐ rem (pred p * δ) p) :
    Γ ⊢[PRAAx] neg (b ≐ power p d H b p) := by
  ipra_enter [fixedPt] with [h,hb,miss,sq] using [neg]
  have small := constant_of_fixed h hb fixedPt.eqSymm
  exact (inert_scalar_miss (pos h) miss small).impE ((scalar_product h small small).eqSymm.eqTrans sq)

theorem inert_zero_parts (h : Γ ⊢[PRAAx] valid p d H) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (miss : Γ ⊢[PRAAx] noRoot p δ) (sq : Γ ⊢[PRAAx] mul p d H b b ≐ rem (pred p * δ) p)
    (first : Γ ⊢[PRAAx] signedValue p d H x b A C L ≐ zero)
    (second : Γ ⊢[PRAAx] signedValue p d H x (power p d H b p) A C L ≐ zero) :
    Γ ⊢[PRAAx] scan p d H x A L L ≐ zero ⋏ scan p d H x C L L ≐ zero :=
  signed_zero_parts h hb (power_lt h b p) (inert_distinct h hb miss sq) first second

#print axioms inert_distinct
#print axioms inert_zero_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
