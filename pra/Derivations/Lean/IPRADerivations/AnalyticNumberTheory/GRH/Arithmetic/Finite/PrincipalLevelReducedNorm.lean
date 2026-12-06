import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelReducedKey

/-! Recover the original integral norm coordinates from a collision
of the reduced-form keys. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReducedNorm

open_ipra
open PrincipalLevelQuadraticForm (middle norm principal_norm productFirst productSecond value)
open PrincipalLevelReductionStep (State valid reduced)
open PrincipalLevelReducedKey (key key_injective)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- First integral-basis coordinate of the product norm. -/
def first (s t : State n) : ZT n := productFirst s.form s.x s.y t.x t.y

/-- Second integral-basis coordinate of the product norm. -/
def second (s t : State n) : ZT n := productSecond s.x s.y t.x t.y

/-- The equal keys allow both primes to be read in one form.
Its two computed integral coordinates have norm equal to their
product. -/
theorem norm_of_equal_keys (D p q : PTm n) (s t : State n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] valid D p s) (rs : Γ ⊢[PRAAx] reduced s)
    (ht : Γ ⊢[PRAAx] valid D q t) (rt : Γ ⊢[PRAAx] reduced t)
    (same : Γ ⊢[PRAAx] key s ≐ key t) :
    Γ ⊢[PRAAx] ZT.eq (norm (ZT.ofNat D) (first s t) (second s t)) (ZT.ofNat (p*q)) := by
  have coefficients := key_injective D p q s t hD hs rs ht rt same
  have values : Γ ⊢[PRAAx] ZT.eq (value s.form t.x t.y) (value t.form t.x t.y) := by
    ipra_lc [value, middle]
      ZT.toZ Γ (ZT.sq t.x) * ZT.toZ_eq coefficients.andE₁ +
      2 * ZT.toZ Γ t.x * ZT.toZ Γ t.y * ZT.toZ_eq coefficients.andE₂.andE₁ +
      ZT.toZ Γ (ZT.sq t.y) * ZT.toZ_eq coefficients.andE₂.andE₂
  have represented : Γ ⊢[PRAAx] ZT.eq (value s.form t.x t.y) (ZT.ofNat q) :=
    ZT.derive ((ZT.toZ_eq values).trans (ZT.toZ_eq ht.andE₂.andE₂.andE₂))
  exact principal_norm (ZT.ofNat D) s.form s.x s.y t.x t.y p q
    hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂ represented

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReducedNorm
