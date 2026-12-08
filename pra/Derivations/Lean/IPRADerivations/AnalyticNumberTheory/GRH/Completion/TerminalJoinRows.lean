import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalNamedCovolumeComparison

/-!
# The four terminal rows from the arithmetic height budget

The terminal comparison is a conjunction of four inequalities between natural-number terms at one
common denominator (`rows` below): the rank fraction `(2N²b)·v ≤ (2N²b+1)·r`, the rounding reserve
`10·(e_u+e_l) ≤ r·U`, and the rows `upperVolume`, `lowerVolume` of `TerminalSignedComparison`,

    v₊ + r·t + 2r·g₋ ≤ v₋ + r·H + r·s + r·U + 2r·g₊ + e_u,
    v·H + 2r·g₊ + v₋ ≤ v₊ + 9v·U + 2r·g₋ + e_l.

Two existing partial routes end at these rows. The short side
(`TerminalNamedCovolumeComparison.terminal_volumes_of_named_covolume`) fixes the volume halves
`v₊ = r·H + r·s + r·U + 2r·g₊ + e_u`, `v₋ = r·t + 2r·g₋` (the two halves of `shortExponent`); at these
halves the upper row is an identity. The long side
(`EffectiveIndexPayment.lower_volume_of_index_charge`) derives the lower row, for arbitrary halves,
from the height budget `TerminalLongFormBudget.heightBudget` at the index charge of the translates.

This module joins them, for arbitrary terms in an arbitrary context and at a loss of the form
`U = (A·logB⁴)·Z`:

* `rows_of_height_budget`: the four rows from the rank fraction, the reserve, the upper row at some
  halves `v₊`, `v₋`, the level allowance, the translate count and the height budget at the same halves;
* `upper_volume_at_short_halves`: at the halves `shortPos`, `shortNeg` the upper row holds with no
  hypothesis; `rows_at_short_halves` is the join at these halves, with no short-side hypothesis;
* `height_of_retained`, `retained_of_height`: at these halves the height budget is equivalent to the
  inequality `retainedBudget`,
  `v·H + r·t ≤ r·H + r·s + r·U + 2·idx + completionCost + v·(ℓ+U) + e_u + e_l`,
  in which the gain halves do not occur;
* `retained_of_upper_and_height`: the upper row and the height budget at any common halves give the
  retained inequality, hence the height budget at the halves of the short exponent. The join at these
  halves is therefore the weakest form of the hypotheses;
* `main_of_rows`: the four rows give `t ≤ s + 11·U` (the main inequality).

Nothing here proves the height budget, the rank fraction, the translate count, the level allowance,
the reserve or (for general halves) the upper row. They are the hypotheses of `rows_of_height_budget`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinRows

open_ipra
open TerminalSignedComparison (upperVolume lowerVolume main_inequality_from_original_rank)
open TerminalLongFormBudget (rankFactor completionCost heightBudget)
open TerminalNamedCovolumeComparison (shortExponent)
open EffectiveIndexPayment (indexCharge lower_volume_of_index_charge)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The four conjuncts of the terminal comparison at arbitrary terms: cutoff `N`, level `b`, selected
rank `r`, target dimension `v`, main amount `H`, loss unit `U`, left and right amounts `t`, `s`, volume
halves `vp`, `vm`, gain halves `gp`, `gm` and rounding errors `eu`, `el`. -/
def rows (N level r v H U t s vp vm gp gm eu el : PTm k) : Fm PTm k :=
  le ((two*(N*N)*level)*v) ((two*(N*N)*level+one)*r) ⋏
    le (num 10*(eu+el)) (r*U) ⋏ upperVolume r H U t s vp vm gp gm eu ⋏
    lowerVolume r v H U vp vm gp gm el

/-- The positive half of the cleared short-form exponent, `r·H + r·s + r·U + 2r·g₊ + e_u`. -/
def shortPos (r H U s gp eu : PTm k) : PTm k := r*H+r*s+r*U+two*r*gp+eu

/-- The negative half of the cleared short-form exponent, `r·t + 2r·g₋`. -/
def shortNeg (r t gm : PTm k) : PTm k := r*t+two*r*gm

/-- The two halves are those of `TerminalNamedCovolumeComparison.shortExponent`. -/
theorem short_exponent_halves (r H U t s gp gm eu : PTm k) :
    shortExponent r H U t s gp gm eu = ⟨shortPos r H U s gp eu, shortNeg r t gm⟩ := rfl

/-- The retained inequality: the sum of the two volume rows after the volume and gain halves cancel,
with the index, completion and level allowances of the long side not yet paid. -/
def retainedBudget (N level levelNumerator r v H U t s idx eu el : PTm k) : Fm PTm k :=
  le (v*H+r*t)
    (r*H+r*s+r*U+two*idx+completionCost N level levelNumerator r v+v*(levelNumerator+U)+eu+el)

/-- At the halves of the short exponent the upper volume row is an identity. -/
theorem upper_volume_at_short_halves (r H U t s gp gm eu : PTm k) :
    Γ ⊢[PRAAx] upperVolume r H U t s (shortPos r H U s gp eu) (shortNeg r t gm) gp gm eu := by
  unfold upperVolume shortPos shortNeg
  exact le_congr (by ipra_ring) (by ipra_ring) (le_refl ((r*H+r*s+r*U+two*r*gp+eu)+(r*t+two*r*gm)))

/-- At the halves of the short exponent the height budget follows from the retained inequality. -/
theorem height_of_retained (N level levelNumerator r v H U t s gp gm idx eu el : PTm k)
    (h : Γ ⊢[PRAAx] retainedBudget N level levelNumerator r v H U t s idx eu el) :
    Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H U (shortPos r H U s gp eu) (shortNeg r t gm)
      gp gm idx el := by
  unfold retainedBudget at h
  unfold heightBudget shortPos shortNeg
  ipra_le sl h

/-- At the halves of the short exponent the height budget gives the retained inequality. -/
theorem retained_of_height (N level levelNumerator r v H U t s gp gm idx eu el : PTm k)
    (h : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H U (shortPos r H U s gp eu)
      (shortNeg r t gm) gp gm idx el) :
    Γ ⊢[PRAAx] retainedBudget N level levelNumerator r v H U t s idx eu el := by
  unfold heightBudget shortPos shortNeg at h
  unfold retainedBudget
  ipra_le sl h

/-- The upper volume row and the height budget at the same volume halves give the retained
inequality: the halves and the gains cancel. -/
theorem retained_of_upper_and_height
    (N level levelNumerator r v H U t s vp vm gp gm idx eu el : PTm k)
    (upper : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (h : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H U vp vm gp gm idx el) :
    Γ ⊢[PRAAx] retainedBudget N level levelNumerator r v H U t s idx eu el := by
  unfold upperVolume at upper
  unfold heightBudget at h
  unfold retainedBudget
  ipra_le sl upper + sl h

/-- **The join.** The four terminal rows at a loss `(A·logB⁴)·Z` from the rank fraction, the reserve,
the upper row at the halves `vp`, `vm`, the level allowance, the translate count and the height budget
at the same halves and at the index charge of the translates. -/
theorem rows_of_height_budget
    (N level levelNumerator r v H t s vp vm gp gm eu el translates dimR A logB logDen Z : PTm k)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level*v) ((rankFactor N level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*((A*pw logB (num 4))*Z)))
    (upper : Γ ⊢[PRAAx] upperVolume r H ((A*pw logB (num 4))*Z) t s vp vm gp gm eu)
    (levelPay : Γ ⊢[PRAAx] le levelNumerator ((A*pw logB (num 4))*Z))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*v*logB))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H ((A*pw logB (num 4))*Z) vp vm gp gm
      (indexCharge translates dimR A logB logDen Z) el) :
    Γ ⊢[PRAAx] rows N level r v H ((A*pw logB (num 4))*Z) t s vp vm gp gm eu el := by
  have lower := lower_volume_of_index_charge N level levelNumerator r v H vp vm gp gm el translates
    dimR A logB logDen Z hrv rank levelPay count height
  unfold rows
  exact .andI rank (.andI reserve (.andI upper lower))

/-- **The join at the halves of the short exponent.** No short-side hypothesis remains: the upper row
is an identity and the height budget is taken at the halves `shortPos`, `shortNeg`. -/
theorem rows_at_short_halves
    (N level levelNumerator r v H t s gp gm eu el translates dimR A logB logDen Z : PTm k)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level*v) ((rankFactor N level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*((A*pw logB (num 4))*Z)))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator ((A*pw logB (num 4))*Z))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*v*logB))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H ((A*pw logB (num 4))*Z)
      (shortPos r H ((A*pw logB (num 4))*Z) s gp eu) (shortNeg r t gm) gp gm
      (indexCharge translates dimR A logB logDen Z) el) :
    Γ ⊢[PRAAx] rows N level r v H ((A*pw logB (num 4))*Z) t s
      (shortPos r H ((A*pw logB (num 4))*Z) s gp eu) (shortNeg r t gm) gp gm eu el :=
  rows_of_height_budget N level levelNumerator r v H t s _ _ gp gm eu el translates dimR A logB logDen Z
    hrv rank reserve (upper_volume_at_short_halves r H _ t s gp gm eu) levelPay count height

/-- The four rows give the main inequality `t ≤ s + 11·U`, for a positive selected rank at most the
target dimension, a positive cutoff and a level at least five. -/
theorem main_of_rows (N level r v H U t s vp vm gp gm eu el : PTm k)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hN : Γ ⊢[PRAAx] le one N) (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (h : Γ ⊢[PRAAx] rows N level r v H U t s vp vm gp gm eu el) :
    Γ ⊢[PRAAx] le t (s+num 11*U) := by
  unfold rows at h
  exact main_inequality_from_original_rank hr hrv hN hLevel h.andE₁ h.andE₂.andE₁
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinRows
