import IPRADerivations.Foundations.NaturalDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.CertificateTest
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistTail

/-!
# Certified lower bounds for the principal twist

A passing residual test at `N` gives `E ≤ D · |Â_N(χ₀)|`, where `χ₀`
is the principal character modulo `Q` and `Â_N` evaluates the twisted
vector. For `M ≥ N` the error in the same inequality at `M` is bounded
by `D · ⌊d/2⌋ · φ(Q) · w(N+1)`. This is the finite principal-twist
case of `thm:cert` in `chapters/disks.tex`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance (absd absd_transfer)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: the principal character `(gaUnitB, 0)` modulo `Q` -/

/-- **Target 1**, multiplicativity of the positive part: `S(xy mod Q) = S(x) S(y) + 0 · 0` for `x, y < Q`
(`S = gaUnitB`, `Q ≥ 1`). -/
theorem gaUnit_mulP {Q : PTm k} (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift Q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      (inst2 gaUnitB (rem (var 1 * var 0) (Syn.shift (Syn.shift Q))) (Syn.shift (Syn.shift Q)) ≐
        inst2 gaUnitB (var 1) (Syn.shift (Syn.shift Q)) * inst2 gaUnitB (var 0) (Syn.shift (Syn.shift Q)) +
        inst2 (zero : PTm 2) (var 1) (Syn.shift (Syn.shift Q)) *
          inst2 (zero : PTm 2) (var 0) (Syn.shift (Syn.shift Q)))))) :=
  prin_mulP hQ

/-- **Target 1**, multiplicativity of the negative part: `0 = S(x) · 0 + 0 · S(y)` for `x, y < Q`. -/
theorem gaUnit_mulM (Q : PTm k) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift Q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      (inst2 (zero : PTm 2) (rem (var 1 * var 0) (Syn.shift (Syn.shift Q))) (Syn.shift (Syn.shift Q)) ≐
        inst2 gaUnitB (var 1) (Syn.shift (Syn.shift Q)) * inst2 (zero : PTm 2) (var 0) (Syn.shift (Syn.shift Q)) +
        inst2 (zero : PTm 2) (var 1) (Syn.shift (Syn.shift Q)) *
          inst2 gaUnitB (var 0) (Syn.shift (Syn.shift Q)))))) :=
  prin_mulM Q

/-- **Target 1**, the bound: `S(x) + 0 ≤ 1` for `x < Q`. -/
theorem gaUnit_bound (Q : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      le (inst2 gaUnitB (var 0) (Syn.shift Q) + inst2 (zero : PTm 2) (var 0) (Syn.shift Q)) (succ zero)) :=
  prin_bound Q

/-- **Target 1**, the unit, positive part: `S(1 mod Q) = 1` for `Q ≥ 1`. -/
theorem gaUnit_oneP {Q : PTm k} (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 gaUnitB (rem (succ zero) Q) Q ≐ succ zero :=
  prin_oneP hQ

/-- **Target 1**, the unit, negative part: `0(1 mod Q) = 0`. -/
theorem gaUnit_oneM (Q : PTm k) : Γ ⊢[PRAAx] inst2 (zero : PTm 2) (rem (succ zero) Q) Q ≐ zero :=
  prin_oneM Q

/-! ## Target 2: the residual test at the twisted vector -/

/-- **Target 2**: `ga_cert_test` at the twisted vector `U^κ_N = (twTabPB rwG, twTabMB rwG)` (parameter
`twPar N Q y d`) and the principal character `(gaUnitB, 0)` modulo `Q ≥ 1` (`q = t = Q`): if `‖V‖₁ ≥ 1` and
`D · ‖c · e − U^κ_N ∗ V‖₁ + ‖V‖₁ · E ≤ D · c`, then `E ≤ D · |evP U^κ_N − evM U^κ_N|`. -/
theorem twist_cert_value (vp vm : PTm 2) (c D E : PTm k) {N Q y d v : PTm k}
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm Q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (twTabPB rwG) (twTabMB rwG) vp vm))
            (gaSubNB (gaSPosB (twTabPB rwG) (twTabMB rwG) vp vm))
          Q (pairT (pairT c Q) (gaPar Q (twPar N Q y d) v)) +
        gaNorm vp vm Q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E (D *
      absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q)) :=
  ga_cert_test (twTabPB rwG) (twTabMB rwG) vp vm gaUnitB (zero : PTm 2) c D E (q := Q) (u := twPar N Q y d)
    (v := v) (t := Q) hQ (gaUnit_mulP hQ) (gaUnit_mulM Q) (gaUnit_bound Q) (gaUnit_oneP hQ) (gaUnit_oneM Q)
    hV hT

/-- Transfer a passing residual test to any later truncation with the exact count factor. -/
theorem twist_certified_lower_count (vp vm : PTm 2) (c D E : PTm k) {N M d Q K a b v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm Q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (twTabPB rwG) (twTabMB rwG) vp vm))
            (gaSubNB (gaSPosB (twTabPB rwG) (twTabMB rwG) vp vm))
          Q (pairT (pairT c Q) (gaPar Q (twPar N Q (pairT K (pairT a b)) d) v)) +
        gaNorm vp vm Q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E
      (D * absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q)
          (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q) +
        D * (half d * Totient.phi Q * rootWeight K a b (succ N))) := by
  have h := twist_cert_value vp vm c D E (N := N) (y := pairT K (pairT a b)) (d := d) hQ hV hT
  exact absd_transfer h (twist_eval_cauchy_count hp hodd hQ hc K a b hNM)

/-- The previous estimate with factor `2dQ`. -/
theorem twist_certified_lower (vp vm : PTm 2) (c D E : PTm k) {N M d Q K a b v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm Q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (twTabPB rwG) (twTabMB rwG) vp vm))
            (gaSubNB (gaSPosB (twTabPB rwG) (twTabMB rwG) vp vm))
          Q (pairT (pairT c Q) (gaPar Q (twPar N Q (pairT K (pairT a b)) d) v)) +
        gaNorm vp vm Q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E
      (D * absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q)
          (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q) +
        D * (two * (d * Q) * rootWeight K a b (succ N))) :=
  le_trans (twist_certified_lower_count vp vm c D E (K := K) (a := a) (b := b) hp hodd hQ hc hNM hV hT)
    (add_le_add_left _ (mul_le_mul_left D (mul_le_mul_right _ (twist_count_le_budget d Q))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
