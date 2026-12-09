import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev

/-!
# Lower bounds for floor-quotient harmonic suffixes and doublings

For `S(N, F) = ∑_{j<N} ⌊F / (j + 1)⌋` (`Harmonic.S`):

* `harmonic_suffix_lower`: `r · F ≤ (A + r) · (S(A + r, F) ∸ S(A, F)) + r · (A + r)` (each
  quotient `⌊F / (j + 1)⌋` is at least `F / (j + 1) - 1` and `j + 1 ≤ A + r`);
* `harmonic_doubling`: `F ≤ 2 · (S(2 A, F) ∸ S(A, F)) + 2 A` for `1 ≤ A`;
* `harmonic_doublings`: `k · F ≤ 2 · (S(2^k · A, F) ∸ S(A, F)) + 2 · 2^k · A` for `1 ≤ A`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLower

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_at_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem le_succ_quo_mul (f d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] le f (succ (quo f d) * d) := by
  have dm := div_mod_at (x := f) hd
  have hlt : Γ ⊢[PRAAx] le (succ (rem f d)) d := dm.andE₂
  ipra_le sl hlt + 1 with natEq dm.andE₁

private def lowerLaw (A F r : PTm n) : Fm PTm n :=
  le (r * F) ((A + r) * monus (S (A + r) F) (S A F) + r * (A + r))
ipra_subst lowerLaw [S]

/-- A finite harmonic suffix of length `r` after `A`, with integer quotient weights, is at
least `r·F/(A+r) - r`, with the denominator cleared. -/
theorem harmonic_suffix_lower (A F r : PTm n) :
    Γ ⊢[PRAAx] le (r * F) ((A + r) * monus (S (A + r) F) (S A F) + r * (A + r)) := by
  have all : Γ ⊢[PRAAx] .all (lowerLaw (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_lowerLaw]
    · unfold lowerLaw
      exact le_congr (zero_mul F).eqSymm (.eqRefl _) (zero_le _)
    · let a := Syn.shift A
      let f := Syn.shift F
      let i : PTm (n + 1) := var 0
      let Δ := lowerLaw a f i :: Γ.map Fm.shift
      let e := monus (S (a + i) f) (S a f)
      let q := quo f (succ (a + i))
      have start : Δ ⊢[PRAAx] S (a + i) f ≐ S a f + e := eq_add_of_le (S_mono f (le_add_right a i))
      have read : Δ ⊢[PRAAx] S (a + succ i) f ≐ S (a + i) f + q :=
        (congrAp2 (sumF hB) (add_succ a i) (.eqRefl f)).eqTrans (S_at_succ (a + i) f)
      have next : Δ ⊢[PRAAx] monus (S (a + succ i) f) (S a f) ≐ e + q :=
        Common.monus_of_eq (read.eqTrans ((congrAdd start (.eqRefl q)).eqTrans (add_assoc _ _ _)))
      have old : Δ ⊢[PRAAx] le (i * f) ((a + i) * e + i * (a + i)) := Prf.hyp0
      have top : Δ ⊢[PRAAx] le f (succ q * succ (a + i)) :=
        le_succ_quo_mul f (succ (a + i)) (Common.succ_pos (a + i))
      have grow : Δ ⊢[PRAAx] le ((a + i) * e + i * (a + i) + succ q * succ (a + i))
          (succ (a + i) * (e + q) + succ i * succ (a + i)) :=
        le_of_eq_add (d := e + i) (by ipra_ring)
      exact le_congr (succ_mul i f).eqSymm
        (congrAdd (congrMul (add_succ a i).eqSymm next.eqSymm) (congrMul (.eqRefl _) (add_succ a i).eqSymm))
        (le_trans (add_le_add₂ old top) grow)
  change Γ ⊢[PRAAx] lowerLaw A F r
  ipra_simpa_inst [subst_lowerLaw] using all.allE r

/-- One doubling of the cutoff adds at least `F/2 - A` to the harmonic sum. -/
theorem harmonic_doubling (A F : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le F (two * monus (S (A + A) F) (S A F) + two * A) :=
  Common.mul_cancel_le hA (le_congr (.eqRefl _) (by ipra_ring) (harmonic_suffix_lower A F A))

private def doubleLaw (A F k : PTm n) : Fm PTm n :=
  le (k * F) (two * monus (S (pw two k * A) F) (S A F) + two * (pw two k * A))
ipra_subst doubleLaw [S]

/-- `k` doublings of the cutoff add at least `k·F/2 - 2^k·A` to the harmonic sum. -/
theorem harmonic_doublings (A F k : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (k * F) (two * monus (S (pw two k * A) F) (S A F) + two * (pw two k * A)) := by
  have all : Γ ⊢[PRAAx] .all (doubleLaw (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_doubleLaw]
    · unfold doubleLaw
      exact le_congr (zero_mul F).eqSymm (.eqRefl _) (zero_le _)
    · let a := Syn.shift A
      let f := Syn.shift F
      let i : PTm (n + 1) := var 0
      let Δ := doubleLaw a f i :: Γ.map Fm.shift
      let P := pw two i * a
      let e := monus (S P f) (S a f)
      let δ := monus (S (P + P) f) (S P f)
      have ha : Δ ⊢[PRAAx] le one a := by simpa [Δ, a, Fm.shift, Syn.shift, one] using hA.shift.wk
      have hpow : Δ ⊢[PRAAx] le one (pw two i) := pw_one_le Common.one_le_two i
      have hP : Δ ⊢[PRAAx] le one P := Common.one_le_mul _ _ hpow ha
      have below : Δ ⊢[PRAAx] le a P := le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hpow)
      have start : Δ ⊢[PRAAx] S P f ≐ S a f + e := eq_add_of_le (S_mono f below)
      have read : Δ ⊢[PRAAx] S (P + P) f ≐ S P f + δ := eq_add_of_le (S_mono f (le_add_right P P))
      have next : Δ ⊢[PRAAx] monus (S (P + P) f) (S a f) ≐ e + δ :=
        Common.monus_of_eq (read.eqTrans ((congrAdd start (.eqRefl δ)).eqTrans (add_assoc _ _ _)))
      have double : Δ ⊢[PRAAx] pw two (succ i) * a ≐ P + P :=
        (congrMul (pw_succ two i) (.eqRefl a)).eqTrans (by dsimp only [P]; ipra_ring)
      have target : Δ ⊢[PRAAx] monus (S (pw two (succ i) * a) f) (S a f) ≐ e + δ :=
        (congrMonus (congrAp2 (sumF hB) double (.eqRefl f)) (.eqRefl _)).eqTrans next
      have old : Δ ⊢[PRAAx] le (i * f) (two * e + two * P) := Prf.hyp0
      have step : Δ ⊢[PRAAx] le f (two * δ + two * P) := harmonic_doubling P f hP
      have regroup : Δ ⊢[PRAAx] two * e + two * P + (two * δ + two * P) ≐ two * (e + δ) + two * (P + P) := by
        ipra_ring
      exact le_congr (succ_mul i f).eqSymm
        (regroup.eqTrans (congrAdd (congrMul (.eqRefl two) target.eqSymm) (congrMul (.eqRefl two) double.eqSymm)))
        (add_le_add₂ old step)
  change Γ ⊢[PRAAx] doubleLaw A F k
  ipra_simpa_inst [subst_doubleLaw] using all.allE k

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLower
