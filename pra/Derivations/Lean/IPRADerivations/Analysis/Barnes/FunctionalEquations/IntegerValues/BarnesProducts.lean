import IPRADerivations.Analysis.Barnes.FunctionalEquations.IntegerValues.BarnesInteger
import IPRADerivations.Analysis.RationalArithmetic.Powers.Pochhammer
import IPRADerivations.Core.SumTactics

/-!
# Finite products in the Barnes functional equation

Packet: `analysis/barnes_g_ipra_2026-11-16`, Section 4. The monomial
cancellation used in `eq:finite-ratio` is proved after clearing denominators,
with both the cutoff and the argument variables of the object formula.
The positive-integer instances of `eq:gamma-finite-product` and
`eq:gamma-finite-quotient` use the existing Barnes and factorial symbols.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.BarnesProducts

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.BarnesInteger (barnes barnes_succ barnes_pos)
open LeanProofs.IPRA.Analysis.Pochhammer (poch poch_zero poch_succ)
open LeanProofs.IPRA.Combinatorics.Binomial (quo_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- The numerator factor `(z + i + 1)^(i + 1)`. -/
abbrev upperBody : PTm 2 := pw (succ (var 1 + var 0)) (succ (var 0))
/-- The denominator factor `(z + i)^(i + 1)`. -/
abbrev lowerBody : PTm 2 := pw (var 1 + var 0) (succ (var 0))

abbrev upper (N z : PTm n) : PTm n := ap2 (prodF upperBody) N z
abbrev lower (N z : PTm n) : PTm n := ap2 (prodF lowerBody) N z

theorem upper_zero (z : PTm n) : Γ ⊢[PRAAx] upper zero z ≐ one := prod_zero _ _
theorem lower_zero (z : PTm n) : Γ ⊢[PRAAx] lower zero z ≐ one := prod_zero _ _

theorem upper_succ (N z : PTm n) :
    Γ ⊢[PRAAx] upper (succ N) z ≐ upper N z * pw (succ (z + N)) (succ N) := by
  simpa [inst2] using (prod_succ (Γ := Γ) upperBody N z)

theorem lower_succ (N z : PTm n) :
    Γ ⊢[PRAAx] lower (succ N) z ≐ lower N z * pw (z + N) (succ N) := by
  simpa [inst2] using (prod_succ (Γ := Γ) lowerBody N z)

/-- Variables `0 = N`, `1 = z`. -/
abbrev cancellationFormula : Fm PTm 2 :=
  upper (var 0) (var 1) * poch (var 1) (var 0) ≐
    pw (var 1 + var 0) (var 0) * lower (var 0) (var 1)

/-- The cleared monomial cancellation behind `eq:finite-ratio`, including
the zero cutoff and zero argument. -/
theorem finite_ratio (N z : PTm n) :
    Γ ⊢[PRAAx] upper N z * poch z N ≐ pw (z + N) N * lower N z := by
  ipra_induct N using [subst_ap2]
  · ipra_sum_unfold! with [poch_zero z, pw_zero (z + zero)]
  · ipra_step [ih]
    ipra_rw [upper_succ, lower_succ, poch_succ,
      pw_succ (Syn.shift z + var 0) (var 0),
      congrAp2 powF (.eqRefl (succ (var 0))) (add_succ (Syn.shift z) (var 0))]
    ipra_lc [Syn.shift] 𝔞 (pw (succ (Syn.shift z + var 0)) (succ (var 0))) *
      (𝔞 (Syn.shift z) + 𝔞 (var 0)) * natEq ih

theorem finite_ratio_sentence : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 cancellationFormula :=
  closeUniv 2 (finite_ratio (var 0) (var 1))

/-- The factors are `Γ(k + i + 1) = (k + i)!` at natural `k` and `i`. -/
abbrev gammaBody : PTm 2 := fact (var 1 + var 0)
abbrev gammaProduct (N k : PTm n) : PTm n := ap2 (prodF gammaBody) N k

theorem gammaProduct_zero (k : PTm n) : Γ ⊢[PRAAx] gammaProduct zero k ≐ one := prod_zero _ _

theorem gammaProduct_succ (N k : PTm n) :
    Γ ⊢[PRAAx] gammaProduct (succ N) k ≐ gammaProduct N k * fact (k + N) := by
  simpa [inst2] using (prod_succ (Γ := Γ) gammaBody N k)

/-- Variables `0 = N`, `1 = k`. -/
abbrev gammaFormula : Fm PTm 2 :=
  barnes (var 1 + var 0) ≐ barnes (var 1) * gammaProduct (var 0) (var 1)

/-- `eq:gamma-finite-product` at all positive integer arguments,
`G(k + N + 1) = G(k + 1) ∏_{i<N} Γ(k + i + 1)`. -/
theorem gamma_finite_product (N k : PTm n) :
    Γ ⊢[PRAAx] barnes (k + N) ≐ barnes k * gammaProduct N k := by
  ipra_induct N using [subst_ap2]
  · ipra_rw [add_zero, gammaProduct_zero]; ipra_ring
  · ipra_step [ih]
    ipra_rw [add_succ, barnes_succ, gammaProduct_succ, ih]; ipra_ring

theorem gamma_finite_product_sentence : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 gammaFormula :=
  closeUniv 2 (gamma_finite_product (var 0) (var 1))

/-- `eq:gamma-finite-quotient` at positive integers, with exact division. -/
theorem gamma_finite_quotient (N k : PTm n) :
    Γ ⊢[PRAAx] quo (barnes (k + N)) (barnes k) ≐ gammaProduct N k :=
  quo_of_eq (barnes_pos k) (gamma_finite_product N k)

/-- Variables `0 = N`, `1 = k`. -/
abbrev gammaQuotientFormula : Fm PTm 2 :=
  quo (barnes (var 1 + var 0)) (barnes (var 1)) ≐ gammaProduct (var 0) (var 1)

theorem gamma_finite_quotient_sentence :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 gammaQuotientFormula :=
  closeUniv 2 (gamma_finite_quotient (var 0) (var 1))

#print axioms finite_ratio_sentence
#print axioms gamma_finite_product_sentence
#print axioms gamma_finite_quotient_sentence

end LeanProofs.IPRA.Analysis.BarnesProducts
