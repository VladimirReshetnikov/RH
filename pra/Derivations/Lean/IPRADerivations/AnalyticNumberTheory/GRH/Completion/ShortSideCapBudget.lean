import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinNamedCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalStagedShortCovolumeComparison
import IPRADerivations.Core.CertificateTactics

/-!
# The short-side budget in terms of the prime-remainder amounts

The short-side theorems of `TerminalStagedShortCovolumeComparison` bound a squared covolume by
`exp(b/Dc)` for any signed numerator `b` with `r·a ≤ b`, where `a/Dc` is the exponent that caps every
one of the `r` selected columns. The join `TerminalJoinNamedCovolume.near_bound_of_named_covolume`
needs this bound at one specific numerator, the short exponent

    shortExponent = r·height + r·W + r·U + 2r·gp + eu − (r·T + 2r·gm),

with `T = left s n t M` (the positive near remainder with the negative far remainders, cleared),
`W = right s n t M` (the opposite signs) and `U = loss s n t M` (the loss unit). The only place where
the per-column exponent meets the prime remainders is therefore the inequality `r·a ≤ shortExponent`.
This module names it and reads it:

* `shortBudget`: the formula `r·a ≤ shortExponent` at the arguments of the join;
* `short_budget_cleared`: it follows from the inequality between natural-number terms
  `r·a⁺ + shortNegHalf ≤ shortPosHalf + r·a⁻`, at the two volume halves of the join;
* `columnIdentification` and `short_budget_of_identification`: for the per-column exponent of the
  source proof, `a = final = main − remainder + lossNum + 2·(gain − err − bNum)`, the budget follows
  from four term-by-term comparisons, `main ≤ height`, `T − W ≤ remainder`, `lossNum ≤ U`,
  `gain − err − bNum ≤ gp − gm`, for every `r` and every `eu`. This is the identification of the
  `remainder` argument of `final` with the near and far prime-remainder terms;
* `final_at_exact_loss`: `final = intermediate` when `lossNum = lossCost`. In general
  `final − intermediate = lossNum − lossCost`, so the seven numerators of the source exponent enter the
  short side only through `intermediate` (in the caps) and `final` (in the budget).

Nothing here proves the budget or any of the four comparisons. They are the hypotheses `h` of
`short_budget_cleared` and of `short_budget_of_identification`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapBudget

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNamedCovolumeComparison (shortExponent)
open TerminalSourceShortExponent (final gainBudget intermediate lossCost)
open TerminalJoinRows (shortPos shortNeg)
open TerminalJoinComparison (shortPosAt shortNegAt)
open TerminalJoinNearBound (left right loss shortPosHalf shortNegHalf)

section Arbitrary

variable {k : ℕ} {Δ : List (Fm PTm k)}

/-- With the loss numerator equal to the loss cost, the final exponent is the intermediate one: in
general `final − intermediate = lossNum − lossCost`. -/
theorem final_at_exact_loss (main remainder gain err bNum projection : ZT k) :
    Δ ⊢[PRAAx] ZT.eq (final main remainder gain err bNum (lossCost err bNum projection))
      (intermediate main remainder gain err projection) := by
  apply ZT.derive
  simp only [final, intermediate, gainBudget, lossCost, ZT.toZ_add, ZT.toZ_sub]
  ring

/-- `r` copies of the final exponent are at most `S` when its four parts are bounded by `H`, `R`, `L`,
`G` and `r·(H − R + L + 2G) ≤ S`. -/
theorem scaled_final_le (r : PTm k) (main remainder gain err bNum lossNum H R L G S : ZT k)
    (hMain : Δ ⊢[PRAAx] zle main H) (hRem : Δ ⊢[PRAAx] zle R remainder)
    (hLoss : Δ ⊢[PRAAx] zle lossNum L) (hGain : Δ ⊢[PRAAx] zle (gainBudget gain err bNum) G)
    (hS : Δ ⊢[PRAAx] zle (ZT.ofNat r*(H-R+L+G+G)) S) :
    Δ ⊢[PRAAx] zle (ZT.ofNat r*final main remainder gain err bNum lossNum) S := by
  unfold final
  ipra_zle zsl hS+𝔞 r*(zsl hMain+zsl hRem+zsl hLoss+2*zsl hGain)

/-- The short exponent is `r·(H − (T − W) + U + 2·(gp − gm))` plus the rounding error `eu`. -/
theorem short_exponent_split (r H U T W gp gm eu : PTm k) :
    Δ ⊢[PRAAx] zle
      (ZT.ofNat r*(ZT.ofNat H-(ZT.ofNat T-ZT.ofNat W)+ZT.ofNat U+(ZT.ofNat gp-ZT.ofNat gm)+
        (ZT.ofNat gp-ZT.ofNat gm)))
      (shortExponent r H U T W gp gm eu) := by
  apply zle_of_toZ eu
  simp only [shortExponent, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat]
  rw [toZ_def]
  ipra_simps
  ring

end Arbitrary

variable {Γ : List (Fm PTm 1)}

/-- The signed prime-remainder amount `T − W` of the terminal comparison at the arguments of the join:
the positive near remainder and the negative far remainders, minus the negative near remainder and the
positive far remainders, at the common cleared denominator. -/
def remainderAmount (s : Inputs) (n t M : PTm 1) : ZT 1 :=
  ZT.ofNat (left s n t M)-ZT.ofNat (right s n t M)

/-- **Short budget** (package A2). `r·a ≤ r·height + r·W + r·U + 2r·gp + eu − r·T − 2r·gm`.

Here `a` is the signed numerator, at the common denominator `Dc`, of the exponent that caps the squared
norm of each selected short column: `‖column j‖² ≤ exp(a/Dc)` for `j < r`. Hadamard's inequality bounds
the squared covolume of the `r` columns by `exp(r·a/Dc)`. The budget says that this total is at most
the short exponent of the terminal comparison, in which the local colengths have been summed to the
amounts `T`, `W` built from the near and far prime remainders and to the loss unit `U`. In the source
proof `a` is `final main remainder gain err bNum lossNum = main − remainder + lossNum +
2·(gain − err − bNum)` (main amount, prime remainder, archimedean loss, nonsplit-prime gain after its
two deductions). -/
def shortBudget (s : Inputs) (n t M r height gp gm eu : PTm 1) (a : ZT 1) : Fm PTm 1 :=
  zle (ZT.ofNat r*a)
    (shortExponent r height (loss s n t M) (left s n t M) (right s n t M) gp gm eu)

/-- **Column identification** (package A2). The four term-by-term comparisons between the parts of the
per-column exponent `final` and the terms of the terminal comparison:

* `main ≤ height`: the main amount of the column is at most the main amount of the comparison;
* `T − W ≤ remainder`: the prime remainder subtracted in the column exponent is at least the signed
  remainder amount of the comparison;
* `lossNum ≤ U`: the archimedean loss is at most one loss unit;
* `gain − err − bNum ≤ gp − gm`: the net gain is at most the signed gain of the comparison. -/
def columnIdentification (s : Inputs) (n t M height gp gm : PTm 1)
    (main remainder gain err bNum lossNum : ZT 1) : Fm PTm 1 :=
  zle main (ZT.ofNat height) ⋏ zle (remainderAmount s n t M) remainder ⋏
    zle lossNum (ZT.ofNat (loss s n t M)) ⋏
    zle (gainBudget gain err bNum) (ZT.ofNat gp-ZT.ofNat gm)

/-- The short budget from the inequality between natural-number terms at the volume halves of the
join: `r·a⁺ + (r·T + 2r·gm) ≤ (r·height + r·W + r·U + 2r·gp + eu) + r·a⁻`. -/
theorem short_budget_cleared (s : Inputs) (n t M r height gp gm eu : PTm 1) (a : ZT 1)
    (h : Γ ⊢[PRAAx] le (r*a.pos+shortNegHalf s n t M r gm)
      (shortPosHalf s n t M r height gp eu+r*a.neg)) :
    Γ ⊢[PRAAx] shortBudget s n t M r height gp gm eu a := by
  unfold shortBudget
  refine zle_of_comb (sl h) ?_ (nn_sl h)
  simp only [sl_def, shortExponent, shortPosHalf, shortNegHalf, shortPosAt, shortNegAt, shortPos,
    shortNeg, left, right, loss, ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [toZ_def]
  ipra_simps
  ring

/-- **The budget from the identification.** The four comparisons give the short budget for the
per-column exponent `final`, for every number `r` of columns and every rounding error `eu`. -/
theorem short_budget_of_identification (s : Inputs) (n t M r height gp gm eu : PTm 1)
    (main remainder gain err bNum lossNum : ZT 1)
    (h : Γ ⊢[PRAAx] columnIdentification s n t M height gp gm main remainder gain err bNum lossNum) :
    Γ ⊢[PRAAx] shortBudget s n t M r height gp gm eu
      (final main remainder gain err bNum lossNum) := by
  unfold columnIdentification remainderAmount at h
  exact scaled_final_le r main remainder gain err bNum lossNum _ _ _ _ _ h.andE₁ h.andE₂.andE₁
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
    (short_exponent_split r height (loss s n t M) (left s n t M) (right s n t M) gp gm eu)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapBudget
