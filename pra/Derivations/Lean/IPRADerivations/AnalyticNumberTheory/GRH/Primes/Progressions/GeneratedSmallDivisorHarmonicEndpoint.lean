import IPRADerivations.Foundations.StandardModel.StandardSequence
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedNonprincipalReportGrids
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallDivisorHarmonicGridEndpoint

/-!
# The harmonic report checker from generated grid acceptance

At fixed input numerals the bounded principal scan and the generated
nonprincipal scan supply the literal grid bits. The nonprincipal table
chosen for a character is reused at both cutoffs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedSmallDivisorHarmonicEndpoint

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.StandardSequence (eval_entry)
open Riemann.RiemannIPRA (termValue)
open DirichletCharacter
open ComparatorHarmonicLogTransfer (reportSmallDivisorHarmonicSyntax)
open SmallDivisorHarmonicGridEndpoint (gridAt_congr prove_small_divisor_harmonic_of_accepted_grids)
open GeneratedNonprincipalReportGrids (generatedBitUpTo exists_matching_accepted_packet)
open GeneratedExponentTables (tables)
open NonprincipalReportGridAcceptance (nonprincipalAt read_nonprincipalAt packetAt)
open NonprincipalExponentCoefficient (TableMatches)
open LiteralCharacterBounds (characterAtNumeral characterAtNumeral_apply_nat)
open OneSidedReportScaleTerms (read_reportLT read_reportJT)
open CountedGridResolutionTerm (read_resolutionT)
open WiderBoxCountedMargin (resolution_pos)
open ReportGridAcceptance (principalFamilyBitUpTo read_principalFamilyBitUpTo read_principalAt)
open StandardArithmetic (eval_add eval_mul eval_two eval_shift)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped Fm

variable {k : ℕ}

/-- Re-express the same accepted nonprincipal grid at literal numerals. -/
theorem nonprincipalAt_acceptance_at_numerals (C q h N y : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (ha : termValue (nonprincipalAt C q h N y) e = 1) :
    termValue (nonprincipalAt (num (termValue C e)) (num (termValue q e)) (num (termValue h e))
      (num (termValue N e)) (num (termValue y e)) : PTm 0) Fin.elim0 = 1 := by
  apply (read_nonprincipalAt (num (termValue C e)) (num (termValue q e)) (num (termValue h e))
    (num (termValue N e)) (num (termValue y e)) Fin.elim0 (by rwa [eval_numeral])).2
  refine (gridAt_congr hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 ((read_nonprincipalAt C q h N y e hq).1 ha)
  · rw [read_reportLT]
    exact Nat.succ_pos _
  · rw [read_resolutionT]
    exact resolution_pos _ _ _
  all_goals simp only [read_resolutionT, eval_add, read_reportJT, read_reportLT, eval_numeral]

/-- Literalizing the table code and order preserves the same character interpretation. -/
theorem tableMatches_at_numerals (C q h : PTm k) (e : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) (ha : TableMatches C q h e χ) :
    TableMatches (num (termValue C e)) (num (termValue q e)) (num (termValue h e))
      Fin.elim0 (characterAtNumeral χ) := by
  intro i hi
  have hi' : i < termValue q e := by simpa only [eval_numeral] using hi
  have hh := ha i hi'
  change (termValue (entry (num (termValue C e)) (num i) : PTm 0) Fin.elim0 = 0 ∧ _) ∨ _
  have he : termValue (entry (num (termValue C e)) (num i) : PTm 0) Fin.elim0 =
      termValue (entry C (num i)) e := by
    simp only [eval_entry, eval_numeral]
  rw [he]
  simpa only [characterAtNumeral_apply_nat,eval_numeral] using hh

/-- The two actual executable scans at the small-divisor cutoff supply a closed
iPRA derivation of the report's harmonic check at the given numerals. -/
theorem prove_small_divisor_harmonic_of_generated_acceptance (d t : ℕ)
    (hp : termValue (principalFamilyBitUpTo (num (d+1)) (num ((t+100).sqrt)) (num (t+100)) : PTm 0) Fin.elim0 = 1)
    (hnp : termValue (generatedBitUpTo (num (d+1)) (num ((t+100).sqrt)) (num (t+100)) : PTm 0) Fin.elim0 = 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  let e : Fin 0 → ℕ := Fin.elim0
  let m : PTm 0 := num (d+1)
  let U : PTm 0 := num ((t+100).sqrt)
  let N : PTm 0 := num (t+100)
  have hm : 0 < termValue m e := by simp only [m,eval_numeral]; exact Nat.succ_pos _
  have mem {q : ℕ} (hd : q ∣ d+1) : q ∈ (d+1).divisors :=
    Nat.mem_divisors.2 ⟨hd,(Nat.succ_pos _).ne'⟩
  refine prove_small_divisor_harmonic_of_accepted_grids d t ?_ ?_
  · intro q hq hsmall hd y hy
    have principal := (read_principalFamilyBitUpTo m U N e hm).1 hp
    have cert := read_principalAt (num q) (num (t+100)) (num y) Fin.elim0
    simp only [m, U, N, eval_numeral] at principal
    simp only [eval_numeral] at cert
    exact (cert hq).2 (principal q (mem hd) hsmall y hy)
  · intro q hq hsmall hd χ hχ
    let : NeZero q := ⟨hq.ne'⟩
    have packet := exists_matching_accepted_packet m U N e hm hnp (q := q)
    simp (config := {zeta := false}) only [m, U, eval_numeral] at packet
    obtain ⟨i,hi⟩ := packet (mem hd) hsmall χ hχ
    let v : Fin 2 → ℕ := Fin.cases i (Fin.cases q e)
    let up := fun a : PTm 0 => Syn.shift (Syn.shift a)
    let qT : PTm 2 := var 1
    let p := packetAt (up (tables U)) qT (var 0)
    let C := sndT p
    let h := fstT p
    have hqv : termValue qT v = q := rfl
    have hNv : termValue (up N) v = t+100 := by simp only [v,up,eval_shift,N,eval_numeral]
    have hNv₂ : termValue (two*up N) v = 2*(t+100) := by rw [eval_mul,eval_two,hNv]
    change TableMatches C qT h v χ ∧ 0 < termValue h v ∧
      termValue (nonprincipalAt C qT h (up N) (up N)) v = 1 ∧
      termValue (nonprincipalAt C qT h (up N) (two*up N)) v = 1 at hi
    refine ⟨num (termValue C v),termValue h v,hi.2.1,tableMatches_at_numerals C qT h v χ hi.1,?_⟩
    intro y hy
    rcases hy with rfl | rfl
    · have hb := nonprincipalAt_acceptance_at_numerals C qT h (up N) (up N) v hq hi.2.2.1
      simpa only [hqv,hNv] using hb
    · have hb := nonprincipalAt_acceptance_at_numerals C qT h (up N) (two*up N) v hq hi.2.2.2
      simpa only [hqv,hNv,hNv₂] using hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedSmallDivisorHarmonicEndpoint
