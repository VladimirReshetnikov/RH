import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicLogTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReportGridAcceptance

/-!
# Accepted report grids supply the actual harmonic check at numerals

Only the positive divisors within the square-root cutoff are used. For a
nonprincipal character the accepted grids must concern the same exponent
table that matches that character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallDivisorHarmonicGridEndpoint

open_ipra
open Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open LiteralCharacterBounds (PrincipalEvidence NonprincipalEvidence characterAtNumeral
  hasCharacterBounds_of_gridEvidence)
open ComparatorHarmonicLogTransfer (HasSmallDivisorCharacterBounds reportSmallDivisorHarmonicSyntax
  prove_small_divisor_harmonic_at_numerals)
open OneSidedReportScale (reportJ reportL)
open OneSidedReportScaleTerms (read_reportJT read_reportLT)
open ReportGridAcceptance (principalAt read_principalAt)
open NonprincipalReportGridAcceptance (nonprincipalAt read_nonprincipalAt)
open CountedGridResolutionTerm (read_resolutionT)
open WiderBoxCountedMargin (resolution resolution_pos)
open NonprincipalExponentCoefficient (TableMatches)

export NonprincipalExponentRightBox (gridAt_values gridAt_congr)

/-- A principal bit accepted at the scheduled resolution is the literal
principal grid evidence used in the contour bound. -/
theorem principalEvidence_of_report_acceptance (q n y : ℕ) (hq : 0 < q)
    (h : termValue (principalAt (num q) (num n) (num y) : PTm 0) Fin.elim0 = 1) :
    PrincipalEvidence q n y := by
  have cert := read_principalAt (num q) (num n) (num y) Fin.elim0
  simp only [eval_numeral] at cert
  exact ⟨resolution q (reportL n) (reportJ q y+8), resolution_pos _ _ _, (cert hq).1 h⟩

set_option maxRecDepth 1500 in
/-- A nonprincipal bit provides the scheduled grid for the same matching
exponent table. The computed and literal schedule terms have identical values. -/
theorem nonprincipalEvidence_of_report_acceptance {q n y h : ℕ} (χ : DirichletCharacter ℂ q)
    (C : PTm 0) (hq : 0 < q) (hh : 0 < h)
    (hm : TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ))
    (hb : termValue (nonprincipalAt C (num q) (num h) (num n) (num y)) Fin.elim0 = 1) :
    NonprincipalEvidence χ n y := by
  let δ := resolution q (reportL n) (reportJ q y+8)
  have qr : 0 < termValue (num q : PTm 0) Fin.elim0 := by rwa [eval_numeral]
  have cert := (read_nonprincipalAt C (num q) (num h) (num n) (num y) Fin.elim0 qr).1 hb
  refine ⟨C,h,δ,hh,resolution_pos _ _ _,hm,?_⟩
  apply (NonprincipalExponentGridFormula.holds_gridFormula_iff C (num q) (num h) (num (reportJ q y))
    (num (reportL n)) (num (reportJ q y+8)) (num δ) Fin.elim0 qr
    (by rw [eval_numeral]; exact Nat.succ_pos _) (by rw [eval_numeral]; exact resolution_pos _ _ _)).2
  refine (gridAt_congr qr ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_).1 cert
  · rw [read_reportLT]
    exact Nat.succ_pos _
  · rw [read_resolutionT]
    exact resolution_pos _ _ _
  all_goals simp only [δ, read_resolutionT, eval_add, read_reportJT, read_reportLT, eval_numeral]

/-- Applying the full divisor-family contour receiver to each small
modulus only uses evidence for small divisors of the original modulus. -/
theorem hasSmallDivisorCharacterBounds_of_gridEvidence (m n : ℕ) (hn : 100 ≤ n)
    (hp : ∀ q, 0 < q → q ≤ n.sqrt → q ∣ m →
      ∀ y : ℕ, y = n ∨ y = 2*n → PrincipalEvidence q n y)
    (hnp : ∀ q, 0 < q → q ≤ n.sqrt → q ∣ m →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ y : ℕ, y = n ∨ y = 2*n → NonprincipalEvidence χ n y) :
    HasSmallDivisorCharacterBounds m n := by
  intro q hq hqSmall hqm
  have hr (r : ℕ) (h : r ∈ q.divisors) : 0 < r ∧ r ≤ n.sqrt ∧ r ∣ m := by
    have hrq := Nat.dvd_of_mem_divisors h
    exact ⟨Nat.pos_of_mem_divisors h, (Nat.le_of_dvd hq hrq).trans hqSmall, hrq.trans hqm⟩
  have hc := hasCharacterBounds_of_gridEvidence q n hq (hqSmall.trans (Nat.sqrt_le_self _)) hn
    (fun r h y hy => hp r (hr r h).1 (hr r h).2.1 (hr r h).2.2 y hy)
    (fun r h χ hχ y hy => hnp r (hr r h).1 (hr r h).2.1 (hr r h).2.2 χ hχ y hy)
  exact hc q (Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩)

/-- Accepted literal grids and matching exponent tables for the small
divisor moduli suffice for a closed iPRA proof of the bounded harmonic
check at the given inputs. The same table is used at both cutoffs. -/
theorem prove_small_divisor_harmonic_of_accepted_grids (d t : ℕ)
    (hp : ∀ q, 0 < q → q ≤ (t+100).sqrt → q ∣ d+1 →
      ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
        termValue (principalAt (num q) (num (t+100)) (num y) : PTm 0) Fin.elim0 = 1)
    (hnp : ∀ q, 0 < q → q ≤ (t+100).sqrt → q ∣ d+1 →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∃ (C : PTm 0) (h : ℕ), 0 < h ∧
          TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ) ∧
          ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
            termValue (nonprincipalAt C (num q) (num h) (num (t+100)) (num y)) Fin.elim0 = 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  apply prove_small_divisor_harmonic_at_numerals
  refine hasSmallDivisorCharacterBounds_of_gridEvidence (d+1) (t+100) (by omega) ?_ ?_
  · intro q hq hsmall hd y hy
    exact principalEvidence_of_report_acceptance q (t+100) y hq (hp q hq hsmall hd y hy)
  · intro q hq hsmall hd χ hχ y hy
    obtain ⟨C,h,hh,hm,hbits⟩ := hnp q hq hsmall hd χ hχ
    exact nonprincipalEvidence_of_report_acceptance χ C hq hh hm (hbits y hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallDivisorHarmonicGridEndpoint
