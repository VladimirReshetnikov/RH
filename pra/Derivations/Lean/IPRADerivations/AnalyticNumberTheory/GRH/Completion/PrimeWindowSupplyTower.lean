import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyReduction

/-!
# The fixed-base tower statement behind the principal prime-window supply

`towerSupply T` is one object formula with four free variables `M`, `A`, `e`, `W` and a threshold
term `T` in the two variables `M`, `A`:

    1 ≤ M,  4 ∣ M,  2 ≤ e,  M^e ≤ W^A,  T(M, A) ≤ W
      ⟹  for every `L` with `2^W ≤ L ≤ 2^(W^A)` there is a prime `p ≡ 1 (mod M^e)` with
          `L ≤ p ≤ 2^W · L`.

It is the integer form, on the binary logarithmic scale, of the statement that primes congruent to
one modulo a power of a fixed multiple of four occur in every logarithmic window of length `W`
starting between `W` and `W^A`, for moduli up to `W^A`. The threshold depends on the base `M` and
the exponent `A` only: not on the level `e`, the width `W` or the start `L`.

`start_supply_of_tower` instantiates a derivation of `towerSupply T` in the empty context at
arbitrary terms in an arbitrary context. The module does not derive `towerSupply T` for any `T`.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyTower

open_ipra
open PrimeWindowSupplyReduction (startSupply subst_startSupply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The fixed-base tower statement with threshold `T`. Free variables: `M = var 0`, `A = var 1`,
`e = var 2`, `W = var 3`. In `T` the variable `0` is the base `M` and the variable `1` is the
exponent `A`. -/
def towerSupply (T : PTm 2) : Fm PTm 4 :=
  le one (var 0) ⟶ dvd (two*two) (var 0) ⟶ le two (var 2) ⟶
    le (pw (var 0) (var 2)) (pw (var 3) (var 1)) ⟶ le (inst2 T (var 0) (var 1)) (var 3) ⟶
      startSupply (pw (var 0) (var 2)) (var 3) (var 1)

/-- The tower statement at arbitrary terms: base `M`, exponent `A`, level `e` and width `W`. -/
theorem start_supply_of_tower (T : PTm 2)
    (tower : ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T) (M A e W : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (four : Γ ⊢[PRAAx] dvd (two*two) M)
    (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw W A))
    (large : Γ ⊢[PRAAx] le (inst2 T M A) W) :
    Γ ⊢[PRAAx] startSupply (pw M e) W A := by
  have h : Γ ⊢[PRAAx] le one M ⟶ dvd (two*two) M ⟶ le two e ⟶ le (pw M e) (pw W A) ⟶
      le (inst2 T M A) W ⟶ startSupply (pw M e) W A := by
    simpa [towerSupply, subst_startSupply] using
      inst (Γ := Γ) tower (![M, A, e, W] : Fin 4 → PTm n)
  exact ((((h.impE hM).impE four).impE he).impE level).impE large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyTower
