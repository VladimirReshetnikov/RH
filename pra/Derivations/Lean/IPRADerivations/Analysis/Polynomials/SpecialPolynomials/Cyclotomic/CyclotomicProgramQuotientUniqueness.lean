import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Uniqueness of the quotient coefficients of a monic division

The proof of `GaussianRationalMonicRemainderUniqueness.remainder_coefficients_unique`
already shows that the quotient difference vanishes. Reuse its intermediate
lemmas to recover equality of quotient entries when both coefficient lists are
canonical. The original lengths, monic leading coefficient and decomposition
are sufficient.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramQuotientUniqueness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientL1 (subCoefficients sub_lookup)
open GaussianRationalGridCoefficientEquality (gridEqual)
open GaussianRationalHorner (evaluate qzero qadd canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (sub_length)
open GaussianRationalPolynomialBuffers (leftPad)
open GaussianRationalPolynomialDegree (allZero)
open GaussianRationalPolynomialProduct (product)
open GaussianRationalSyntheticDivision (qone canonicalCoefficients canonical_coefficient_at)
open GaussianTranslatedNonconstant (recode_eq zero_prefix_at)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open private GaussianRationalMonicRemainderUniqueness.balanced_difference
    GaussianRationalMonicRemainderUniqueness.difference_value
    GaussianRationalMonicRemainderUniqueness.equal_difference_grid
    GaussianRationalMonicRemainderUniqueness.quotient_difference_zero
  from IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The difference of two decompositions -/

theorem balanced_difference (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a) (hd : Γ ⊢[PRAAx] canonical d)
    (h : Γ ⊢[PRAAx] qadd a b ≐ qadd c d) : Γ ⊢[PRAAx] qsub a c ≐ qsub d b :=
  GaussianRationalMonicRemainderUniqueness.balanced_difference a b c d ha hd h

theorem difference_value (F Q P R S m d z : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] evaluate (product F (subCoefficients Q P (succ d)) m d) z ≐
      evaluate (leftPad (subCoefficients S R m) (succ d)) z :=
  GaussianRationalMonicRemainderUniqueness.difference_value F Q P R S m d z hF hQ hP hR hS h

theorem equal_difference_grid (F Q P R S m d : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) :
    Γ ⊢[PRAAx] gridEqual (product F (subCoefficients Q P (succ d)) m d)
      (leftPad (subCoefficients S R m) (succ d)) (m+d) :=
  GaussianRationalMonicRemainderUniqueness.equal_difference_grid F Q P R S m d hF hQ hP hR hS h

/-- The difference of the two quotients has only zero coefficients. -/
theorem quotient_difference_zero (F V W m d : PTm n)
    (hF : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hW : Γ ⊢[PRAAx] length W ≐ m)
    (grid : Γ ⊢[PRAAx] gridEqual (product F V m d) (leftPad W (succ d)) (m+d)) :
    Γ ⊢[PRAAx] allZero V d :=
  GaussianRationalMonicRemainderUniqueness.quotient_difference_zero F V W m d hF hW grid

/-! ### Uniqueness of the quotient -/

/-- **Uniqueness of the quotient coefficients.** Two decompositions `F·Q + R = F·P + S` by the same
monic `F`, with remainders of length `m` and canonical quotients of the same length `d+1`, have
equal quotient coefficients. -/
theorem quotient_entry_unique (F Q P R S m d i : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ d) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] length R ≐ m) (hS : Γ ⊢[PRAAx] length S ≐ m)
    (cQ : Γ ⊢[PRAAx] canonicalCoefficients Q) (cP : Γ ⊢[PRAAx] canonicalCoefficients P)
    (h : Γ ⊢[PRAAx] sameDecomposition F Q P R S) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] entry Q i ≐ entry P i := by
  let V := subCoefficients Q P (succ d)
  let W := subCoefficients S R m
  have z := zero_prefix_at V (succ d) i
    (quotient_difference_zero F V W m d lead (sub_length S R m)
      (equal_difference_grid F Q P R S m d hF hQ hP hR hS h)) hi
  have diff : Γ ⊢[PRAAx] qsub (entry Q i) (entry P i) ≐ qzero := by
    ipra_rw [← recode_eq _ (GaussianRationalMetric.qsub_canonical _ _),
      ← sub_lookup Q P (succ d) i hi, z]
  have same := (GaussianRationalValueEquality.recode_eq_iff_difference_zero _ _).iffMpr diff
  ipra_rw [← recode_eq _ (canonical_coefficient_at _ _ cQ (lt_congr (.eqRefl _) hQ.eqSymm hi)),
    ← recode_eq _ (canonical_coefficient_at _ _ cP (lt_congr (.eqRefl _) hP.eqSymm hi)), same]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramQuotientUniqueness
