import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianRationalIntegralRows
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalPowerMinusOne
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReconstruction
import IPRADerivations.Core.BinderTactics

/-! # Exact integral coefficients of the generated polynomial buffers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalIntegralPolynomialBuffers

open_ipra
open GaussianRationalIntegralRows
  (integral integralRows integral_congr subst_integralRows integral_zero integral_one integral_add integral_sub
    integral_mul integral_scale integral_row_at integral_rows_intro)
open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open GaussianRationalPolynomialBuffers
  (zeros zeros_length zeros_lookup appendZero append_length append_lookup leftPad pad_length pad_lookup
    pad_coefficient_before pad_coefficient_after added added_length added_lookup subst_zeros subst_appendZero subst_leftPad subst_added)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup subst_singleton)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_coefficient subst_eulerCoefficients)
open GaussianRationalPowerMinusOne (monomial monomial_length paddedOne polynomial coefficient_at subst_monomial)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientL1 (subCoefficients sub_lookup subst_subCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

theorem zeros_integral (L : PTm n) : Γ ⊢[PRAAx] integralRows (zeros L) := by
  apply integral_rows_intro
  ipra_enter [hi] using [subst_zeros, subst_length, subst_entry]
  exact integral_congr (zeros_lookup _ _ (lt_congr (.eqRefl _) (zeros_length _) hi)).eqSymm integral_zero

theorem padded_integral (C L i : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L) (hc : Γ ⊢[PRAAx] integralRows C) :
    Γ ⊢[PRAAx] integral (padded C L i) := by
  refine .orE (lt_or_le i L) ?_ ?_
  · exact integral_congr (padded_inside C L i Prf.hyp0).eqSymm
      (integral_row_at C i hc.wk (lt_congr (.eqRefl _) hL.wk.eqSymm Prf.hyp0))
  · exact integral_congr (padded_outside C L i Prf.hyp0).eqSymm integral_zero

theorem append_integral (C : PTm n) (h : Γ ⊢[PRAAx] integralRows C) :
    Γ ⊢[PRAAx] integralRows (appendZero C) := by
  apply integral_rows_intro
  ipra_enter [hi] with [h] using [subst_integralRows, subst_appendZero, subst_length, subst_entry]
  let C₁ := Syn.shift C
  have range := (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) (append_length C₁) hi)
  exact integral_congr (append_lookup C₁ (var 0) range).eqSymm (padded_integral C₁ _ _ (.eqRefl _) h)

theorem left_pad_integral (C t : PTm n) (h : Γ ⊢[PRAAx] integralRows C) :
    Γ ⊢[PRAAx] integralRows (leftPad C t) := by
  apply integral_rows_intro
  ipra_enter [hi] with [h] using [subst_integralRows, subst_leftPad, subst_length, subst_entry]
  let C₁ := Syn.shift C
  let t₁ := Syn.shift t
  let i : PTm (n+1) := var 0
  have range := lt_congr (.eqRefl _) (pad_length C₁ t₁) hi
  have data := pad_lookup C₁ t₁ i range
  refine .orE (lt_or_le i t₁) ?_ ?_
  · exact integral_congr (data.wk.eqTrans (pad_coefficient_before _ _ _ Prf.hyp0)).eqSymm integral_zero
  · have range' := GaussianRationalMonicReconstruction.subtract_bound t₁ (length C₁) i Prf.hyp0 range.wk
    exact integral_congr (data.wk.eqTrans (pad_coefficient_after _ _ _ Prf.hyp0)).eqSymm (integral_row_at _ _ h.wk range')

theorem singleton_integral (a : PTm n) (h : Γ ⊢[PRAAx] integral a) :
    Γ ⊢[PRAAx] integralRows (singleton a) := by
  apply integral_rows_intro
  ipra_enter [hi] with [h] using [GaussianRationalIntegralRows.subst_integral, subst_singleton, subst_length, subst_entry]
  let a₁ := Syn.shift a
  let i : PTm (n+1) := var 0
  have idx : _ ⊢[PRAAx] i ≐ zero := le_antisymm
    ((succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) (singleton_length a₁) hi)) (zero_le _)
  exact integral_congr ((Foundations.SequenceComposition.entry_congr (.eqRefl _) idx).eqTrans
    (singleton_lookup a₁)).eqSymm h

theorem added_integral (A B L : PTm n) (hA : Γ ⊢[PRAAx] length A ≐ L) (hB : Γ ⊢[PRAAx] length B ≐ L)
    (a : Γ ⊢[PRAAx] integralRows A) (b : Γ ⊢[PRAAx] integralRows B) :
    Γ ⊢[PRAAx] integralRows (added A B L) := by
  apply integral_rows_intro
  ipra_enter [hi] with [hA, hB, a, b] using [subst_integralRows, subst_added, subst_length, subst_entry]
  let A₁ := Syn.shift A
  let B₁ := Syn.shift B
  let L₁ := Syn.shift L
  let i : PTm (n+1) := var 0
  have idx := lt_congr (.eqRefl _) (added_length A₁ B₁ L₁) hi
  exact integral_congr (added_lookup A₁ B₁ L₁ i idx).eqSymm
    (integral_add (integral_row_at A₁ i a (lt_congr (.eqRefl _) hA.eqSymm idx))
      (integral_row_at B₁ i b (lt_congr (.eqRefl _) hB.eqSymm idx)))

theorem subtracted_integral (A B L : PTm n) (hA : Γ ⊢[PRAAx] length A ≐ L) (hB : Γ ⊢[PRAAx] length B ≐ L)
    (a : Γ ⊢[PRAAx] integralRows A) (b : Γ ⊢[PRAAx] integralRows B) :
    Γ ⊢[PRAAx] integralRows (subCoefficients A B L) := by
  apply integral_rows_intro
  ipra_enter [hi] with [hA, hB, a, b] using [subst_integralRows, subst_subCoefficients, subst_length, subst_entry]
  let A₁ := Syn.shift A
  let B₁ := Syn.shift B
  let L₁ := Syn.shift L
  let i : PTm (n+1) := var 0
  have idx := lt_congr (.eqRefl _) (GaussianRationalMonicCompanion.sub_length A₁ B₁ L₁) hi
  exact integral_congr (sub_lookup A₁ B₁ L₁ i idx).eqSymm
    (integral_sub (integral_row_at A₁ i a (lt_congr (.eqRefl _) hA.eqSymm idx))
      (integral_row_at B₁ i b (lt_congr (.eqRefl _) hB.eqSymm idx)))

theorem euler_coefficients_integral (A m : PTm n) (hA : Γ ⊢[PRAAx] length A ≐ succ m)
    (a : Γ ⊢[PRAAx] integralRows A) : Γ ⊢[PRAAx] integralRows (eulerCoefficients A m) := by
  apply integral_rows_intro
  ipra_enter [hi] with [hA, a] using [subst_integralRows, subst_eulerCoefficients, subst_length, subst_entry]
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let i : PTm (n+1) := var 0
  have idx := lt_congr (.eqRefl _) (euler_length A₁ m₁) hi
  exact integral_congr (euler_coefficient A₁ m₁ i idx).eqSymm
    (integral_scale _ _ (integral_row_at A₁ i a (lt_congr (.eqRefl _) hA.eqSymm idx)))

theorem monomial_integral (m : PTm n) : Γ ⊢[PRAAx] integralRows (monomial m) := by
  apply integral_rows_intro
  ipra_enter [hi] using [subst_monomial, subst_length, subst_entry]
  let m₁ := Syn.shift m
  let i : PTm (n+1) := var 0
  have e := coefficient_at m₁ i (lt_congr (.eqRefl _) (monomial_length m₁) hi)
  refine .orE (Common.sg_zero_or_one i) ?_ ?_
  · exact integral_congr (e.wk.eqTrans (RationalArithmetic.select_zero _ _ _ Prf.hyp0)).eqSymm integral_one
  · exact integral_congr (e.wk.eqTrans (RationalArithmetic.select_one _ _ _ Prf.hyp0)).eqSymm integral_zero

theorem binomial_integral (m : PTm n) : Γ ⊢[PRAAx] integralRows (polynomial m) :=
  subtracted_integral (monomial m) (paddedOne m) (succ m) (monomial_length m)
    (GaussianRationalPowerMinusOne.padded_one_length m) (monomial_integral m)
    (left_pad_integral _ m (singleton_integral qone integral_one))

end LeanProofs.IPRA.Analysis.GaussianRationalIntegralPolynomialBuffers
