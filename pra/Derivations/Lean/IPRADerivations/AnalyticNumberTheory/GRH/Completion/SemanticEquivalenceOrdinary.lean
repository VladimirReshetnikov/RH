import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForward
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardOrdinary

/-!
# `RiemannIPRA.RH` is true in the standard natural numbers exactly when the Riemann hypothesis holds

`SemanticForward.literal_grh_iff_dirichlet_grh` identifies the truth of `RiemannIPRA.GRH` in the
standard natural numbers with the usual Dirichlet GRH, all moduli at once. Both directions of its
proof work one degree offset at a time. This module states the equivalence for one degree offset
`d`, that is, for the moduli that divide `d + 1`, and reads off the case `d = 0`, which is the
sentence `RiemannIPRA.RH` and the Riemann zeta function.

* `ZeroFreeAt m`: for every divisor `q` of `m` and every Dirichlet character `χ` modulo `q`,
  `L(s, χ) ≠ 0` for `1/2 < re s`, except at the pole of the principal character.
* `vanishesAt_of_zeroFreeAt`: the converse direction, from `SemanticConverse` at the offset `d`.
* `zeroFreeAt_of_vanishesAt`: the forward direction, from `SemanticForwardOrdinary`.
* `vanishesAt_iff_zeroFreeAt`: the compiled excess vanishes at degree offset `d` exactly when the
  `L`-functions of the characters modulo the divisors of `d + 1` have no zero to the right of the
  critical line.
* `zeroFreeRight_of_riemannHypothesis`: Mathlib's `RiemannHypothesis` gives nonvanishing of the
  zeta function for `1/2 < re s`.
* `literal_rh_of_riemannHypothesis`, `literal_rh_iff_riemannHypothesis`: the sentence
  `RiemannIPRA.RH` is true in the standard natural numbers exactly when `RiemannHypothesis` holds.
* `usualDirichletGRH_of_derivation`: a derivation of `RiemannIPRA.GRH` in iPRA implies the usual
  Dirichlet GRH, by soundness and `SemanticForward.dirichlet_grh_of_literal_grh`.

Nothing here proves either side of any of these equivalences.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticEquivalenceOrdinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound packetArgs rh_reading holds_atom)
open DirichletCharacter
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open OneSidedReportScale (reportJ reportL)
open LiteralCharacterBoundsOfZeroFree (ReportBoxesZeroFree prove_grh_matrix_at_numerals_of_zero_free)
open LiteralCharacterNumeralEndpoint (prove_grh_matrix_at_numerals_of_cutoff_lt_degree)
open SemanticConverse (half_lt_re_of_inBox)
open SemanticForwardDirichlet (divisorIndex mem_divisorIndex)
open SemanticForwardMellin (LFunction_ne_zero_of_dyadic_isBigO)
open SemanticForwardOrdinary (VanishesAt)

/-- The generalized Riemann hypothesis for the moduli that divide `m`: for every divisor `q` of `m`
and every Dirichlet character `χ` modulo `q`, `L(s, χ) ≠ 0` for `1/2 < re s`, unless `χ` is principal
and `s = 1`. -/
def ZeroFreeAt (m : ℕ) : Prop :=
  ∀ q, ∀ hq : q ∈ m.divisors,
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- The zero-free report boxes of the modulus `m` from `ZeroFreeAt m`. -/
theorem report_boxes_zero_free {m : ℕ} (h : ZeroFreeAt m) (n : ℕ) : ReportBoxesZeroFree m n := by
  intro q hq
  letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  intro y _
  have hL : 0 < reportL n := Nat.succ_pos _
  refine ⟨fun z hz => ?_, fun χ hχ z hz => h q hq χ z (half_lt_re_of_inBox hL hz) (Or.inl hχ)⟩
  have hre := half_lt_re_of_inBox hL hz
  by_cases h1 : z = 1
  · rw [h1]
    exact LFunctionTrivChar₁_apply_one_ne_zero q
  · rw [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact _root_.mul_ne_zero (sub_ne_zero.2 h1) (h q hq 1 z hre (Or.inr h1))

/-- **Converse, one degree offset.** If the `L`-functions of the characters modulo the divisors of
`d + 1` have no zero to the right of the critical line, the compiled excess vanishes at degree
offset `d`. -/
theorem vanishesAt_of_zeroFreeAt {d : ℕ} (h : ZeroFreeAt (d + 1)) : VanishesAt d := by
  intro t
  have prf : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) := by
    rcases _root_.le_or_gt (d + 1) (t + 100) with hmn | hmn
    · exact prove_grh_matrix_at_numerals_of_zero_free d t hmn (report_boxes_zero_free h (t + 100))
    · exact prove_grh_matrix_at_numerals_of_cutoff_lt_degree d t hmn
  have hs := naturalTerms_sound prf Fin.elim0 (fun B hB => absurd hB List.not_mem_nil)
  have hv := (holds_atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) Fin.elim0).1 hs
  have h0 : termValue (zero : PTm 0) Fin.elim0 = 0 := rfl
  have h1 : termValue (succ zero : PTm 0) Fin.elim0 = 1 := rfl
  rwa [eval_numeral, eval_numeral, h0, h1] at hv

/-- **Forward, one degree offset.** If the compiled excess vanishes at degree offset `d`, the
`L`-functions of the characters modulo the divisors of `d + 1` have no zero to the right of the
critical line. -/
theorem zeroFreeAt_of_vanishesAt {d : ℕ} (hv : VanishesAt d) : ZeroFreeAt (d + 1) := by
  intro q hq
  letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  intro χ s hs hpole
  rcases lt_or_ge s.re 1 with h2 | h2
  · have hqpos := Nat.pos_of_mem_divisors hq
    have hdvd := Nat.dvd_of_mem_divisors hq
    have hle := Nat.le_of_dvd (Nat.succ_pos d) hdvd
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have hk : k ∈ divisorIndex (d + 1) := mem_divisorIndex.2 ⟨by omega, hdvd⟩
    exact LFunction_ne_zero_of_dyadic_isBigO (by omega : 1 ≤ d + 1)
      (fun r hr => SemanticForwardOrdinary.dyadic_isBigO (by omega) (by simpa using hv) hr)
      hk χ hs h2
  · exact LFunction_ne_zero_of_one_le_re χ hpole h2

/-- **One degree offset.** The compiled excess vanishes at degree offset `d` exactly when the
`L`-functions of the characters modulo the divisors of `d + 1` have no zero to the right of the
critical line. -/
theorem vanishesAt_iff_zeroFreeAt (d : ℕ) : VanishesAt d ↔ ZeroFreeAt (d + 1) :=
  ⟨zeroFreeAt_of_vanishesAt, vanishesAt_of_zeroFreeAt⟩

/-- Mathlib's `RiemannHypothesis` gives nonvanishing of the zeta function to the right of the
critical line. -/
theorem zeroFreeRight_of_riemannHypothesis (h : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h2 | h2
  · intro hz
    have hs1 : s ≠ 1 := fun e => by rw [e] at h2; simp at h2
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [hre] at hs
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hhalf := h s hz htriv hs1
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re h2

/-- Nonvanishing of the zeta function to the right of the critical line is `ZeroFreeAt 1`. -/
theorem zeroFreeAt_one (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : ZeroFreeAt 1 := by
  intro q hq
  obtain rfl : q = 1 := by simpa using hq
  intro χ s hs _
  rw [LFunction_modOne_eq]
  exact h s hs

/-- **The converse.** Mathlib's `RiemannHypothesis` implies that the sentence `RiemannIPRA.RH` is
true in the standard natural numbers. -/
theorem literal_rh_of_riemannHypothesis (h : RiemannHypothesis) :
    naturalTerms.Holds RiemannIPRA.RH Fin.elim0 :=
  rh_reading.2 (vanishesAt_of_zeroFreeAt
    (zeroFreeAt_one fun _ hs => zeroFreeRight_of_riemannHypothesis h hs))

/-- **The sentence means the Riemann hypothesis.** `RiemannIPRA.RH` is true in the standard natural
numbers exactly when Mathlib's `RiemannHypothesis` holds. -/
theorem literal_rh_iff_riemannHypothesis :
    naturalTerms.Holds RiemannIPRA.RH Fin.elim0 ↔ RiemannHypothesis :=
  ⟨SemanticForwardOrdinary.riemannHypothesis_of_literal_rh, literal_rh_of_riemannHypothesis⟩

/-- **A derivation of the GRH sentence implies the usual Dirichlet GRH.** iPRA is sound for the
standard natural numbers, and there the sentence implies the analytic statement. -/
theorem usualDirichletGRH_of_derivation
    (d : ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH) : SemanticConverse.UsualDirichletGRH :=
  SemanticForward.dirichlet_grh_of_literal_grh
    (naturalTerms_sound d Fin.elim0 (fun _ hB => nomatch hB))

#print axioms vanishesAt_iff_zeroFreeAt
#print axioms usualDirichletGRH_of_derivation
#print axioms literal_rh_of_riemannHypothesis
#print axioms literal_rh_iff_riemannHypothesis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticEquivalenceOrdinary
