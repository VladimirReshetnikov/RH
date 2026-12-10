import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronGRHEndpoint

/-!
# The input that remains for the closed object GRH judgment

The receiver `RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal` turns one
derivation with two free object variables into `Prf PRAAx [] RiemannIPRA.GRH`. This module names that
derivation once (`UniformReportInput`), splits it into the four local goals that a producer has to
prove (`uniform_report_input_of_local`), and composes them with the receiver (`grh_of_local_reports`).

Everything here is conditional: the four local goals are hypotheses of the theorems, not results.
The module adds no axiom and no object hypothesis. Its purpose is that a change of binder order, of
a shifted variable, of an argument order or of the common base cutoff is seen by the type checker.

Conventions. The two free variables are the offsets `d₀ = var 1` and `t = var 0`; the degree is
`m = d₀ + 1` and the base cutoff is `N = t + 100`. Under the divisor binder the divisor is `var 0`
and `m`, `N` are shifted (`reportModulus`, `reportCutoff`). The principal report takes its
arguments in the order `(q, N, y)` and the retained report in the order `(N, y, q)`. Both use the
base cutoff `N` for the logarithmic scale, also when the evaluated cutoff is `y = 2N`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionInput

open_ipra
open CountedDiskPrincipalAllModuliRealReport (computedPowerReport)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open RetainedCharacterPerronAggregate (reportOrdinalsAccepted)
open RetainedStrictLeftReport (remainingOutsideWideOrdinate)
open RetainedCharacterPerronGRHEndpoint (reportCutoff reportModulus shifted_report_modulus
  acceptedReports grh_of_shifted_report_certificates
  remainingReportInputsWithComputedPrincipal grh_of_reports_with_computed_principal)

/-- The two range guards above which the elementary estimates no longer settle the sentence. -/
abbrev rangeGuards : Fm PTm 2 := largeRange ⋏ sieveLargeRange

/-- The divisor variable under the divisor binder. -/
abbrev divisor : PTm 3 := var 0

/-- The context in which a producer works: the range guards, a divisor `q` of the degree, and
`q ≤ isqrt N`. The order is the one that two implication introductions after the divisor binder
produce. -/
abbrev divisorContext : List (Fm PTm 3) :=
  [le divisor (isqrt reportCutoff), dvd divisor reportModulus, Fm.shift rangeGuards]

/-- The uniform statement of a report test `test N q` on the small divisors of the degree, in the
analytic range. The variables `d₀, t` are free; the divisor is bound in the object language. -/
def UniformInput (test : PTm 3 → PTm 3 → Fm PTm 3) : Prop :=
  ([] : List (Fm PTm 2)) ⊢[PRAAx] rangeGuards ⟶
    Fm.all (dvd divisor reportModulus ⟶ le divisor (isqrt reportCutoff) ⟶ test reportCutoff divisor)

/-- A derivation of the test in the divisor context is a uniform input. -/
theorem uniform_input_of_local {test : PTm 3 → PTm 3 → Fm PTm 3}
    (h : divisorContext ⊢[PRAAx] test reportCutoff divisor) : UniformInput test :=
  .impI (.allI (.impI (.impI h)))

/-- A uniform input gives the test in every extension of the divisor context. -/
theorem local_of_uniform_input {test : PTm 3 → PTm 3 → Fm PTm 3} (h : UniformInput test) :
    divisorContext ⊢[PRAAx] test reportCutoff divisor := by
  have inputs : ([rangeGuards] : List (Fm PTm 2)) ⊢[PRAAx] _ := h.wk.impE Prf.hyp0
  exact (inputs.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0

/-- **The remaining input.** For every divisor `q ≤ isqrt N` of the degree, in the analytic range:
the computed principal report and the retained report outside the paid regions, at the cutoffs
`N` and `2N`. -/
def UniformReportInput : Prop :=
  UniformInput (@remainingReportInputsWithComputedPrincipal 3)

/-- The formula is literally the hypothesis of the receiver. -/
theorem uniformReportInput_iff :
    UniformReportInput ↔
      (([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
        Fm.all (dvd (var 0) (Syn.shift (degreeTm (var 1 : PTm 2))) ⟶
          le (var 0) (isqrt (Syn.shift (cutoffTm (var 0 : PTm 2)))) ⟶
          ((computedPowerReport (var 0) (Syn.shift (cutoffTm (var 0 : PTm 2)))
                (Syn.shift (cutoffTm (var 0 : PTm 2))) ⋏
            computedPowerReport (var 0) (Syn.shift (cutoffTm (var 0 : PTm 2)))
                (two * Syn.shift (cutoffTm (var 0 : PTm 2)))) ⋏
            remainingOutsideWideOrdinate (Syn.shift (cutoffTm (var 0 : PTm 2)))
                (Syn.shift (cutoffTm (var 0 : PTm 2))) (var 0) ⋏
            remainingOutsideWideOrdinate (Syn.shift (cutoffTm (var 0 : PTm 2)))
                (two * Syn.shift (cutoffTm (var 0 : PTm 2))) (var 0)))) :=
  Iff.rfl

/-- The remaining input suffices for the closed object judgment. -/
theorem grh_of_uniform_report_input (h : UniformReportInput) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_reports_with_computed_principal h

/-- The same statement for the four original certificates: the two principal clearance bits and
the two retained ordinal scans. A producer that proves the literal bits uses this interface. -/
def UniformCertificateInput : Prop :=
  UniformInput (@acceptedReports 3)

theorem grh_of_uniform_certificate_input (h : UniformCertificateInput) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_shifted_report_certificates h

/-! ### The four local goals -/

/-- Goal `P_N`: the computed principal report at the cutoff `N`. -/
abbrev PrincipalAtBase : Prop :=
  divisorContext ⊢[PRAAx] computedPowerReport divisor reportCutoff reportCutoff

/-- Goal `P_2N`: the computed principal report at the cutoff `2N`, on the scale of `N`. -/
abbrev PrincipalAtDouble : Prop :=
  divisorContext ⊢[PRAAx] computedPowerReport divisor reportCutoff (two * reportCutoff)

/-- Goal `R_N`: the retained report outside the paid regions at the cutoff `N`. -/
abbrev RetainedAtBase : Prop :=
  divisorContext ⊢[PRAAx] remainingOutsideWideOrdinate reportCutoff reportCutoff divisor

/-- Goal `R_2N`: the retained report outside the paid regions at the cutoff `2N`, on the scale of `N`. -/
abbrev RetainedAtDouble : Prop :=
  divisorContext ⊢[PRAAx] remainingOutsideWideOrdinate reportCutoff (two * reportCutoff) divisor

/-- The four local goals are together equivalent to the remaining input. -/
theorem uniformReportInput_iff_local :
    UniformReportInput ↔
      (PrincipalAtBase ∧ PrincipalAtDouble) ∧ RetainedAtBase ∧ RetainedAtDouble := by
  constructor
  · intro h
    have data := local_of_uniform_input h
    exact ⟨⟨data.andE₁.andE₁, data.andE₁.andE₂⟩, data.andE₂.andE₁, data.andE₂.andE₂⟩
  · rintro ⟨⟨pN, p2N⟩, rN, r2N⟩
    exact uniform_input_of_local (.andI (.andI pN p2N) (.andI rN r2N))

/-- The four local goals give the remaining input. -/
theorem uniform_report_input_of_local (pN : PrincipalAtBase) (p2N : PrincipalAtDouble)
    (rN : RetainedAtBase) (r2N : RetainedAtDouble) : UniformReportInput :=
  uniformReportInput_iff_local.mpr ⟨⟨pN, p2N⟩, rN, r2N⟩

/-- **Conditional assembly.** The four local goals suffice for the closed object judgment. -/
theorem grh_of_local_reports (pN : PrincipalAtBase) (p2N : PrincipalAtDouble)
    (rN : RetainedAtBase) (r2N : RetainedAtDouble) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_uniform_report_input (uniform_report_input_of_local pN p2N rN r2N)

/-- The four original certificates in the divisor context suffice as well. -/
theorem grh_of_local_certificates
    (pN : divisorContext ⊢[PRAAx] leftCertificateBit divisor reportCutoff reportCutoff ≐ one)
    (p2N : divisorContext ⊢[PRAAx] leftCertificateBit divisor reportCutoff (two * reportCutoff) ≐ one)
    (rN : divisorContext ⊢[PRAAx] reportOrdinalsAccepted reportCutoff reportCutoff divisor)
    (r2N : divisorContext ⊢[PRAAx] reportOrdinalsAccepted reportCutoff (two * reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_uniform_certificate_input (uniform_input_of_local (.andI pN (.andI p2N (.andI rN r2N))))

/-! ### Facts that every producer may use in the divisor context -/

/-- The range guards. -/
theorem range_guards : divisorContext ⊢[PRAAx] Fm.shift rangeGuards :=
  Prf.hyp (by simp)

/-- The divisor divides the degree. -/
theorem divisor_dvd : divisorContext ⊢[PRAAx] dvd divisor reportModulus := Prf.hyp1

/-- The divisor is at most the integer square root of the base cutoff. -/
theorem divisor_le_isqrt : divisorContext ⊢[PRAAx] le divisor (isqrt reportCutoff) := Prf.hyp0

/-- The base cutoff is at least `100`. -/
theorem cutoff_ge : divisorContext ⊢[PRAAx] le (num 100) reportCutoff :=
  (shifted_report_modulus divisor_dvd divisor_le_isqrt).andE₁

/-- The doubled cutoff is at least `100`. -/
theorem cutoff_double_ge : divisorContext ⊢[PRAAx] le (num 100) (two * reportCutoff) := by
  ipra_le sl cutoff_ge + 𝔞 reportCutoff

/-- The divisor is positive. -/
theorem divisor_pos : divisorContext ⊢[PRAAx] le one divisor :=
  (shifted_report_modulus divisor_dvd divisor_le_isqrt).andE₂.andE₁

/-- The divisor is at most the base cutoff. -/
theorem divisor_le_cutoff : divisorContext ⊢[PRAAx] le divisor reportCutoff :=
  (shifted_report_modulus divisor_dvd divisor_le_isqrt).andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionInput
