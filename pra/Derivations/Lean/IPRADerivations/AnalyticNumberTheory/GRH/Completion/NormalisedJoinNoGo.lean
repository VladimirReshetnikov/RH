import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoRoom

/-!
# Where the stage-zero no-go breaks for the normalised weights

Notation of `JoinNoGoCap` and `JoinNoGoRoom`: `b = 2^c` the dyadic denominator of the stage zero,
`r` the anchor exponent, `H = 2^h`, `h = ⌊r/2⌋ + 3`, the kernel floor `κ_i ≥ 1/K` (`K = 2^k`), and the
stage-zero germ cap `B = c(x)` on the radius `32`.

The no-go `JoinNoGoRoom.join_no_go` has three steps:

1. **mass** (`JoinNoGoMass.split_mass`): on the first `N' = 2 · 2^(c+r)` nodes the quadrature at
   displacement one is `S ≥ N'/(b H K)`;
2. **cap** (`JoinNoGoCap.cap_mass_false`): the germ cap and `initial` give `S ≤ 2(B+1)`, so a lower
   bound `S ≥ A/Bd` is contradictory as soon as `(2(B+1)+1) Bd ≤ A`;
3. **room** (`JoinNoGoRoom.join_room`): with `A = N'`, `Bd = b H K` that inequality reads
   `(2(B+1)+1) · 2^h · 2^k ≤ 2 · 2^r`, true on the joined grid because `r/2` exceeds
   `k + binaryLength(4(B+1)) + 2`.

For the normalised weights `w_i · 2^(-ν)` (`NormalisedJoinStep.scaledBody`) every term of `S` is
divided by `2^ν`, so step 1 gives `S̃ ≥ N'/(b H K 2^ν)` and step 2 needs the room

  `room_ν :  (2(B+1)+1) · 2^h · K · 2^ν ≤ 2 · 2^r`.

Step 2 itself is unchanged (it is homogeneous: the germ and `initial` are read on the normalised
scale). Proved here, for free terms:

* `norm_room_of_exponent`: `room_ν` holds when `2B + 3 ≤ 2^L` and `L + k + ν + 2 ≤ ⌊r/2⌋`: a
  normalisation `ν ≤ ⌊r/2⌋ - k - L - 2` does NOT escape the no-go;
* `norm_room_false`: `room_ν` is refutable as soon as `ν ≥ r` (for every `B`, `h` and `K ≥ 1`): the
  no-go's step 3 fails, and the lower bound `S̃ ≥ N'/(b H K 2^ν) ≤ 2^(1-h)/K` is consistent with
  every cap `B ≥ 0`.

So the threshold lies between `ν ≈ r/2 - O(k + log B)` (still contradictory) and `ν = r`
(no contradiction from the mass). The upper side (that a cap `B` independent of `r` is consistent,
i.e. that the normalised germs really are bounded by such a `B`) needs an UPPER bound for the
density, which the near rows (one-sided: they bound only the positive part of the remainder `R`)
do not give. With `ρ_i ≤ y_i (2 + C)` (`|R| ≤ C` on the window, an unconditional Chebyshev-type
bound) the tail transform `G(s) = ∑_i w_i (2^r b/n_i)^(s - σ_0)` of the anchored quadrature is at most
`(2 + C) 2^r 2^(1-σ)/(σ-1)` for `Re s = σ > 1` and, continued, at most
`2^r ((2 + C)(r + 1) 2^(1-σ)/(1-σ)⁺ + |F(s)|)` for `σ ≤ 1` (`F` the unanchored transform), so
`ν = r + binaryLength(r + 1) + κ` (`κ` a program of `C`, `u/v` and the cap of `F`) makes the
normalised germs on every stage disk of radius `32` bounded independently of `r`.

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinNoGo

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- **A small normalisation keeps the no-go**: `room_ν` from `2B + 3 ≤ 2^L` and
`L + k + ν + 2 ≤ ⌊R/2⌋`. -/
theorem norm_room_of_exponent (B R L k ν : PTm n) (hL : Γ ⊢[PRAAx] le (succ (two*(B+one))) (pw two L))
    (h : Γ ⊢[PRAAx] le (L+k+ν+num 2) (quo R two)) :
    Γ ⊢[PRAAx] le (succ (two*(B+one))*(pw two (quo R two+num 3)*pw two k*pw two ν)) (two*pw two R) := by
  refine le_trans (mul_le_mul_right _ hL) ?_
  have eq : Γ ⊢[PRAAx] pw two L*(pw two (quo R two+num 3)*pw two k*pw two ν) ≐ pw two (L+(quo R two+num 3)+k+ν) := by
    ipra_rw! [pw_add two (L+(quo R two+num 3)+k) ν, pw_add two (L+(quo R two+num 3)) k, pw_add two L (quo R two+num 3)]
  exact le_congr eq.eqSymm ((pw_succ two R).eqTrans (mul_comm _ _))
    (pw_le_pw_exp Common.one_le_two (by ipra_le sl h+sl (Division.mul_quo_le (x := R) (.eqRefl _ : Γ ⊢[PRAAx] (two : PTm n) ≐ succ one))))

/-- **A normalisation `ν ≥ r` breaks the no-go**: `room_ν` is contradictory for every cap `B`,
every `h` and every `K ≥ 1`. -/
theorem norm_room_false (B h K R ν : PTm n) (φ : Fm PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (hν : Γ ⊢[PRAAx] le R ν)
    (room : Γ ⊢[PRAAx] le (succ (two*(B+one))*(pw two h*K*pw two ν)) (two*pw two R)) :
    Γ ⊢[PRAAx] φ :=
  le_lt_absurd φ room (by
    ipra_le 3*sl (Common.one_le_mul _ _ (pw_one_le Common.one_le_two h) hK)*𝔞 (pw two ν)+
      3*sl (pw_le_pw_exp Common.one_le_two hν)+sl (pw_one_le Common.one_le_two R)+
      2*𝔞 B*𝔞 (pw two h*K*pw two ν))

#print axioms norm_room_of_exponent
#print axioms norm_room_false

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinNoGo
