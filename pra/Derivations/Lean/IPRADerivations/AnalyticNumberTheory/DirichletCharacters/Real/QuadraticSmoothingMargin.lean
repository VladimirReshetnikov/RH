import IPRADerivations.Core.IntCertificates
import IPRADerivations.Foundations.NaturalDistance

/-!
# Clearing the constants in the quadratic smoothing margin

At the cutoff `N = 2(B+1)` and `X = N²`, the square lower bound and the signed
Abel error imply the claimed reciprocal margin whenever the exact weighted
identity holds. All cancellations use positive natural factors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd le_absd_r)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n
private abbrev cutoff (B : PTm k) : PTm k := two * succ B

/-- The exact cleared inequality at the finite reciprocal sum. -/
theorem quadratic_margin_from_sums (B q F : PTm k) (S E T : ZT k)
    (hq : Γ ⊢[PRAAx] le (succ B) q)
    (hS : Γ ⊢[PRAAx] zle (ZT.ofNat (pred (cutoff B) * square (square (cutoff B)))) (ZT.natLit 2 * S))
    (hE : Γ ⊢[PRAAx] le (absd E.pos E.neg) (num 3 * B * F * square (square (cutoff B))))
    (hT : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (two * cube (square (cutoff B))) * T) (ZT.ofNat (num 6 * F) * S + E)) :
    Γ ⊢[PRAAx] le (num 3 * F + num 8 * q * T.neg) (num 8 * q * T.pos) := by
  let X := square (cutoff B)
  have hE' := le_trans (le_absd_r E.pos E.neg) (add_le_add_left _ hE)
  have hc := Common.succ_pos (Γ := Γ) B
  have hn : Γ ⊢[PRAAx] cutoff B ≐ succ (pred (cutoff B)) := Common.pos_mul (Common.succ_pos one) hc
  have hx : Γ ⊢[PRAAx] X ≐ succ (pred X) := Common.pos_mul hn hn
  -- Multiply through by (B+1)² X². The first two slacks give the margin
  -- for B+1, and the last one accounts for increasing B+1 to q.
  refine mul_le_cancel_at (Common.pos_mul (Common.pos_mul hc hc) (Common.pos_mul hx hx)) ?_
  refine le_of_comb (𝔞 q * (3 * 𝔞 F * zsl hS + sl hE') +
    3 * 𝔞 F * 𝔞 (succ B) * 𝔞 (square X) * sl hq) ?_ (by znn)
  ipra_lc [zsl, sl, X, cutoff, cube, square, two, toZ_def E, toZ_def T]
    𝔞 q * ZT.toZ_eq hT - 3 * 𝔞 q * 𝔞 F * 𝔞 (square X) * natEq hn

/-- If `T/F ≥ A/C` and `|F U − D T| ≤ F R`, then `U/D ≥ A/C − R/D`
for positive denominators. Only `F` must be positive for the cleared inequality. -/
theorem transfer_margin_with_rounding (A C F D R : PTm k) (T U : ZT k)
    (hF : Γ ⊢[PRAAx] F ≐ succ (pred F))
    (hT : Γ ⊢[PRAAx] le (A * F + C * T.neg) (C * T.pos))
    (hR : Γ ⊢[PRAAx] le (absd (F * U.pos + D * T.neg) (D * T.pos + F * U.neg)) (F * R)) :
    Γ ⊢[PRAAx] le (A * D + C * U.neg) (C * U.pos + C * R) := by
  have err : Γ ⊢[PRAAx] le (D * T.pos + F * U.neg) (F * U.pos + D * T.neg + F * R) :=
    le_trans (le_absd_r _ _) (add_le_add_left _ hR)
  refine mul_le_cancel_at hF ?_
  ipra_le 𝔞 D * sl hT + 𝔞 C * sl err

/-- A rounding allowance of at most `1/(64q)` leaves `23/(64q)` of a `3/(8q)` margin. -/
theorem reciprocal_margin_after_rounding {q D R : PTm k} (U : ZT k)
    (h : Γ ⊢[PRAAx] le (num 3 * D + num 8 * q * U.neg) (num 8 * q * U.pos + num 8 * q * R))
    (hR : Γ ⊢[PRAAx] le (num 64 * q * R) D) :
    Γ ⊢[PRAAx] le (num 23 * D + num 64 * q * U.neg) (num 64 * q * U.pos) := by
  ipra_le 8 * sl h + sl hR

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
