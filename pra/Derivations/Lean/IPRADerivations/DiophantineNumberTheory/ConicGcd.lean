import IPRADerivations.DiophantineNumberTheory.QuarticStep
import IPRADerivations.DiophantineNumberTheory.ConicLower

/-!
# Cancellation of common factors in the conic parametrization

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Theorem `thm:conic-height`, the control of
cancellation: "Since `gcd(s, t) = 1`, a Bézout identity for `s, t` shows `gcd(sL, tL) = |L|` ... The identities
show that `g` divides `r s²` and `r t²`. Since `s², t²` are coprime, another Bézout identity yields `g ∣ r`. Hence
`g ≤ |r|`." For magnitudes:

* `dvd_of_coprime_pair`: `g ∣ r a`, `g ∣ r b` and `gcd(a, b) = 1` give `g ∣ r` (Bézout, `bezout_at`);
* `le_of_coprime_pair`: then `g ≤ r` for `r ≥ 1`;
* `coprime_squares`: `gcd(s, t) = 1` gives `gcd(s², t²) = 1` (for `s ≥ 1`).
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.ConicGcd

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `g ∣ r a`, `g ∣ r b` and `gcd(a, b) = 1` give `g ∣ r`. -/
theorem dvd_of_coprime_pair {g r a b : PTm n} (_hg : Γ ⊢[PRAAx] g ≐ succ (pred g))
    (h1 : Γ ⊢[PRAAx] dvd g (r * a)) (h2 : Γ ⊢[PRAAx] dvd g (r * b)) (hab : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] dvd g r :=
  Gcd.dvd_of_coprime_pair h1 h2 hab

/-- With `r ≥ 1`, the common divisor is at most `r`. -/
theorem le_of_coprime_pair {g r a b : PTm n} (hg : Γ ⊢[PRAAx] g ≐ succ (pred g)) (hr : Γ ⊢[PRAAx] r ≐ succ (pred r))
    (h1 : Γ ⊢[PRAAx] dvd g (r * a)) (h2 : Γ ⊢[PRAAx] dvd g (r * b)) (hab : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] le g r :=
  dvd_le_of_pos (dvd_of_coprime_pair hg h1 h2 hab) hr

/-- `gcd(s, t) = 1` gives `gcd(s², t²) = 1` for `s ≥ 1`, `t ≥ 1`. -/
alias coprime_squares := QuarticStep.coprime_sq

end LeanProofs.IPRA.DiophantineNumberTheory.ConicGcd

export_ipra DiophantineNumberTheory.ConicGcd (dvd_of_coprime_pair)
