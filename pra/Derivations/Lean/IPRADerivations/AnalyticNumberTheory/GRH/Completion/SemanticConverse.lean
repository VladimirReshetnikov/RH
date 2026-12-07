import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralCharacterBoundsOfZeroFree
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralCharacterNumeralEndpoint
import IPRADerivations.AnalyticNumberTheory.Riemann.StandardReading

/-!
# The analytic Dirichlet GRH implies the standard truth of the arithmetic sentence

`UsualDirichletGRH` is the usual half-plane statement in Mathlib terms: for every modulus `N ≥ 1` and
every Dirichlet character `χ` modulo `N` (primitive or not), `L(s, χ) ≠ 0` whenever `1/2 < re s`, with
the single exception of the pole `s = 1` of the principal character. It is a definition, not a theorem;
nothing in this module or in its imports proves it.

The main theorem `literal_grh_of_dirichlet_grh` is an ordinary Lean implication

    UsualDirichletGRH → naturalTerms.Holds RiemannIPRA.GRH Fin.elim0

whose only hypothesis is the analytic statement. Its conclusion is the truth of the literal arithmetic
sentence `RiemannIPRA.GRH` in the standard natural numbers.

This is a statement about the standard model. For each pair of external naturals `d`, `t` the proof
builds a closed derivation of the matrix instance at the numerals of `d` and `t`
(`prove_grh_matrix_at_numerals_of_dirichlet_grh`) and applies soundness to it. It does not produce a
derivation with free object variables, and so it does not produce `[] ⊢[PRAAx] RiemannIPRA.GRH`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticConverse

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms packetArgs grh_reading
  holds_atom naturalTerms_sound)
open DirichletCharacter
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open OneSidedReportScale (reportJ reportL)
open LiteralCharacterBoundsOfZeroFree (ReportBoxesZeroFree prove_grh_matrix_at_numerals_of_zero_free)
open LiteralCharacterNumeralEndpoint (prove_grh_matrix_at_numerals_of_cutoff_lt_degree)

/-- The usual generalized Riemann hypothesis for Dirichlet `L`-functions, as nonvanishing to the right
of the critical line: for every modulus `N ≥ 1`, every Dirichlet character `χ` modulo `N` and every
complex `s` with `1/2 < re s`, the value `L(s, χ)` is not zero, unless `χ` is the principal character
and `s = 1` (the pole, where Mathlib's `LFunction` takes a conventional value). -/
def UsualDirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- Every point of a report box with positive scale `L` lies strictly to the right of the critical
line: the left edge of the box is `1/2 + 1/(16 L)`. -/
theorem half_lt_re_of_inBox {L H : ℕ} (hL : 0 < L) {z : ℂ} (hz : InBox L H z) : 1/2 < z.re := by
  have hL' : (0 : ℝ) < 16*(L : ℝ) := by positivity
  have hpos : (0 : ℝ) < 1/(16*(L : ℝ)) := one_div_pos.2 hL'
  have hleft : 1/2+1/(16*(L : ℝ)) ≤ z.re := hz.1
  linarith

/-- Under the analytic hypothesis the regularized principal function `(z - 1) L(z, χ₀)`, with its
removable value `∏_{p ∣ q} (1 - 1/p)` at `z = 1`, has no zero to the right of the critical line. The
point `z = 1` needs no hypothesis. -/
theorem regularized_principal_ne_zero_of_dirichlet_grh (h : UsualDirichletGRH) (q : ℕ) [NeZero q]
    {z : ℂ} (hz : 1/2 < z.re) : LFunctionTrivChar₁ q z ≠ 0 := by
  by_cases h1 : z = 1
  · rw [h1]
    exact LFunctionTrivChar₁_apply_one_ne_zero q
  · rw [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact _root_.mul_ne_zero (sub_ne_zero.2 h1) (h q 1 z hz (Or.inr h1))

/-- The analytic hypothesis gives the zero-free report boxes for every modulus `m` and every base
cutoff `n`: for every divisor `q` of `m` and both cutoffs `y = n`, `y = 2n`, the regularized principal
function and every nonprincipal character modulo `q` are nonzero on the box with scale `reportL n` and
height `reportJ q y + 8`. No restriction on `m` or `n` is needed. -/
theorem report_boxes_zero_free_of_dirichlet_grh (h : UsualDirichletGRH) (m n : ℕ) :
    ReportBoxesZeroFree m n := by
  intro q hq
  letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  intro y _
  have hL : 0 < reportL n := Nat.succ_pos _
  exact ⟨fun z hz => regularized_principal_ne_zero_of_dirichlet_grh h q (half_lt_re_of_inBox hL hz),
    fun χ hχ z hz => h q χ z (half_lt_re_of_inBox hL hz) (Or.inl hχ)⟩

/-- Under the analytic hypothesis, for each pair of external naturals `d`, `t` there is a closed
derivation of the matrix of `RiemannIPRA.GRH` at the numerals of `d` and `t`. This is one derivation
for each pair, not a derivation with free object variables. -/
theorem prove_grh_matrix_at_numerals_of_dirichlet_grh (h : UsualDirichletGRH) (d t : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) := by
  rcases _root_.le_or_gt (d+1) (t+100) with hmn | hmn
  · exact prove_grh_matrix_at_numerals_of_zero_free d t hmn
      (report_boxes_zero_free_of_dirichlet_grh h (d+1) (t+100))
  · exact prove_grh_matrix_at_numerals_of_cutoff_lt_degree d t hmn

/-- Under the analytic hypothesis the excess function of the arithmetic sentence vanishes at every
degree offset `d` and cutoff offset `t`. -/
theorem excess_value_zero_of_dirichlet_grh (h : UsualDirichletGRH) (d t : ℕ) :
    PacketLanguage.value RiemannIPRA.excess (packetArgs d 0 0 1 t) = 0 := by
  have hs := naturalTerms_sound (prove_grh_matrix_at_numerals_of_dirichlet_grh h d t) Fin.elim0
    (fun B hB => absurd hB List.not_mem_nil)
  have hv := (holds_atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) Fin.elim0).1 hs
  have h0 : termValue (zero : PTm 0) Fin.elim0 = 0 := rfl
  have h1 : termValue (succ zero : PTm 0) Fin.elim0 = 1 := rfl
  rwa [eval_numeral, eval_numeral, h0, h1] at hv

/-- **The exact semantic converse.** The usual analytic Dirichlet GRH implies that the literal
arithmetic sentence `RiemannIPRA.GRH` is true in the standard natural numbers. The analytic statement
is the only hypothesis. -/
theorem literal_grh_of_dirichlet_grh (h : UsualDirichletGRH) :
    naturalTerms.Holds RiemannIPRA.GRH Fin.elim0 :=
  grh_reading.2 (excess_value_zero_of_dirichlet_grh h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticConverse
