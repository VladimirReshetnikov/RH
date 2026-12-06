import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianRationalIntegralPolynomialBuffers
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorMonicQuotient

/-! # The original monic division preserves integral quotient and remainder rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMonicReductionIntegral

open_ipra
open GaussianRationalIntegralRows
  (integral integralRows integral_congr integral_mul integral_sub integral_row_at integral_rows_intro integral_rows_congr
    subst_integralRows)
open GaussianRationalIntegralPolynomialBuffers
  (zeros_integral padded_integral append_integral left_pad_integral singleton_integral added_integral binomial_integral)
open GaussianRationalMonicCompanion
  (lead companionY companion_lookup companion_length subst_companionY)
open GaussianRationalMonicReduction
  (constant constant_length quotientNext remainderNext quotient remainder quotient_zero remainder_zero quotient_succ remainder_succ
    quotient_length remainder_length subst_quotient subst_remainder)
open GaussianRationalPolynomialBuffers (append_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

theorem companion_integral (P R D : PTm n) (hm : Γ ⊢[PRAAx] le one D)
    (hlP : Γ ⊢[PRAAx] length P ≐ succ D) (hlR : Γ ⊢[PRAAx] length R ≐ D)
    (hP : Γ ⊢[PRAAx] integralRows P) (hR : Γ ⊢[PRAAx] integralRows R) :
    Γ ⊢[PRAAx] integralRows (companionY P R D) := by
  apply integral_rows_intro
  ipra_enter [hi] with [hm, hlP, hlR, hP, hR] using [subst_integralRows, subst_companionY, subst_entry, subst_length]
  let P₁ := Syn.shift P
  let R₁ := Syn.shift R
  let D₁ := Syn.shift D
  let i : PTm (n+1) := var 0
  have index := lt_congr (.eqRefl _) (companion_length P₁ R₁ D₁) hi
  have leadInt := integral_row_at R₁ zero hR (lt_congr (.eqRefl _) hlR.eqSymm hm)
  have coeffInt := integral_row_at P₁ (succ i) hP (lt_congr (.eqRefl _) hlP.eqSymm (Order.succ_le_succ index))
  exact integral_congr (companion_lookup P₁ R₁ D₁ i hlP hlR index).eqSymm
    (integral_sub (padded_integral R₁ D₁ (succ i) hlR hR) (integral_mul leadInt coeffInt))

private theorem constant_integral {a L : PTm n} (h : Γ ⊢[PRAAx] integral a) :
    Γ ⊢[PRAAx] integralRows (constant a L) := left_pad_integral _ _ (singleton_integral a h)

private def integralStageLaw (P S D r : PTm n) : Fm PTm n :=
  le r (length S) ⟶ integralRows (quotient P S D r) ⋏ integralRows (remainder P S D r)
ipra_subst integralStageLaw [subst_length]

private theorem integral_stage_step (P S D r : PTm n) (hm : Γ ⊢[PRAAx] le one D)
    (hlP : Γ ⊢[PRAAx] length P ≐ succ D) (hP : Γ ⊢[PRAAx] integralRows P)
    (hS : Γ ⊢[PRAAx] integralRows S) (hr : Γ ⊢[PRAAx] lt r (length S))
    (ih : Γ ⊢[PRAAx] integralStageLaw P S D r) :
    Γ ⊢[PRAAx] integralRows (quotient P S D (succ r)) ⋏ integralRows (remainder P S D (succ r)) := by
  let Q := quotient P S D r
  let R := remainder P S D r
  have prev := ih.impE (le_of_lt hr)
  have qLen := quotient_length (Γ := Γ) P S D r
  have rLen := remainder_length (Γ := Γ) P S D r
  have hLead := integral_row_at R zero prev.andE₂ (lt_congr (.eqRefl _) rLen.eqSymm hm)
  have hEntry := integral_row_at S r hS hr
  have qNext : Γ ⊢[PRAAx] integralRows (quotientNext Q R r) :=
    added_integral _ _ _ ((append_length Q).eqTrans (congrSucc qLen)) (constant_length _ _ (zero_lt_succ _))
      (append_integral Q prev.andE₁) (constant_integral hLead)
  have rNext : Γ ⊢[PRAAx] integralRows (remainderNext P R D (entry S r)) :=
    added_integral _ _ _ (companion_length _ _ _) (constant_length _ _ hm)
      (companion_integral P R D hm hlP rLen hP prev.andE₂) (constant_integral hEntry)
  exact .andI (integral_rows_congr (quotient_succ P S D r).eqSymm qNext)
    (integral_rows_congr (remainder_succ P S D r).eqSymm rNext)

/-- The original monic division recurrence uses only integral coefficient
operations, at every prefix within the original input buffer. -/
theorem integral_prefix (P S D r : PTm n) (hm : Γ ⊢[PRAAx] le one D)
    (hlP : Γ ⊢[PRAAx] length P ≐ succ D) (hP : Γ ⊢[PRAAx] integralRows P)
    (hS : Γ ⊢[PRAAx] integralRows S) (hr : Γ ⊢[PRAAx] le r (length S)) :
    Γ ⊢[PRAAx] integralRows (quotient P S D r) ⋏ integralRows (remainder P S D r) := by
  let sh := fun t : PTm n => Syn.shift t
  have all : Γ ⊢[PRAAx] .all (integralStageLaw (sh P) (sh S) (sh D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, ⟨trivial, trivial⟩⟩) [sh, subst_integralStageLaw]
    · exact .impI (.andI
        (integral_rows_congr (quotient_zero P S D).eqSymm (zeros_integral one)).wk
        (integral_rows_congr (remainder_zero P S D).eqSymm (zeros_integral D)).wk)
    · have hD₁ : Γ.map Fm.shift ⊢[PRAAx] le one (sh D) := Order.shift_one_le hm
      have hL₁ : Γ.map Fm.shift ⊢[PRAAx] length (sh P) ≐ succ (sh D) := by
        simpa only [Fm.shift, Syn.shift, sh, subst_length, PTm.subst_succ, Fm.subst_eq] using hlP.shift
      have p₁ : Γ.map Fm.shift ⊢[PRAAx] integralRows (sh P) := by
        simpa only [Fm.shift, Syn.shift, sh, subst_integralRows] using hP.shift
      have s₁ : Γ.map Fm.shift ⊢[PRAAx] integralRows (sh S) := by
        simpa only [Fm.shift, Syn.shift, sh, subst_integralRows] using hS.shift
      exact .impI (integral_stage_step (sh P) (sh S) (sh D) (var 0)
        hD₁.wk.wk hL₁.wk.wk p₁.wk.wk s₁.wk.wk Prf.hyp0 Prf.hyp1)
  have law : Γ ⊢[PRAAx] integralStageLaw P S D r := by ipra_simpa_inst [sh, subst_integralStageLaw] using all.allE r
  exact law.impE hr

/-- The actual computed root-of-unity cofactor and the actual remainder
both have unit Gaussian denominators for an integral monic input. -/
theorem integral_power_quotient (F m k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hlF : Γ ⊢[PRAAx] length F ≐ succ m) (hF : Γ ⊢[PRAAx] integralRows F) :
    Γ ⊢[PRAAx] integralRows (GaussianPowerFactorMonicQuotient.cofactor F m k) ⋏
      integralRows (GaussianRationalMonicReduction.reducedRemainder F (GaussianRationalPowerMinusOne.polynomial (succ k)) m (succ k)) :=
  integral_prefix F (GaussianRationalPowerMinusOne.polynomial (succ k)) m (succ (succ k))
    hm hlF hF (binomial_integral (succ k))
    (le_congr (.eqRefl _) (GaussianRationalPowerMinusOne.polynomial_length (succ k)).eqSymm (le_refl _))

end LeanProofs.IPRA.Analysis.GaussianMonicReductionIntegral
