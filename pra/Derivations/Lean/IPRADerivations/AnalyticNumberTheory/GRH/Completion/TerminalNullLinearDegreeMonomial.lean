import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeSum

/-! Read a single sparse term through both padding operations. Its only
possible live coefficient lies at the exponent of the original variable. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalPolynomialBuffers (leftPad pad_lookup pad_coefficient_before
  pad_coefficient_after)
open GaussianRationalRightPadding (pad)
open GaussianRationalMonicReduction (singleton_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem padded_letter_live (c j t i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (t + length (pad (GaussianRationalMonicReduction.singleton c) j)))
    (live : Γ ⊢[PRAAx] neg (entry (leftPad
      (pad (GaussianRationalMonicReduction.singleton c) j) t) i ≐ qzero)) :
    Γ ⊢[PRAAx] i ≐ t := by
  have read := pad_lookup _ _ _ hi
  ipra_cases (lt_or_le i t) as [early,after] with [live,read,hi]
  · exact .botE _ (live.impE (read.eqTrans (pad_coefficient_before _ _ _ early)))
  have next := read.eqTrans (pad_coefficient_after _ _ _ after)
  ipra_cases (lt_or_le t i) as [late,before] with [live,next,hi,after]
  · refine .botE _ (live.impE (next.eqTrans (GaussianRationalRightPadding.outside _ _ _ ?_ ?_)))
    · refine lt_congr (.eqRefl _) (GaussianRationalRightPadding.pad_length _ _) ?_
      ipra_le sl hi with natEq (eq_add_of_le after)
    · refine le_congr (singleton_length _).eqSymm (.eqRefl _) ?_
      ipra_le sl late with - natEq (eq_add_of_le after)
  · exact le_antisymm before after

theorem linear_monomial_exponent (c j H e : PTm n)
    (hj : Γ ⊢[PRAAx] le j H)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient (linearMonomial c j H) H e ≐ qzero)) :
    Γ ⊢[PRAAx] e ≐ j := by
  ipra_cases (lt_or_le H e) as [out,inside] with [hj,live]
  · exact .botE _ (live.impE (exponent_outside _ _ _ out))
  have bound := (GaussianRationalPolynomialBuffers.pad_length _ _).eqSymm.eqTrans
    (linear_monomial_length c j H hj)
  have addr := padded_letter_live c j (monus H j) (monus H e)
    (lt_congr (.eqRefl _) bound.eqSymm (Order.lt_succ_of_le (Common.monus_le_self _ _)))
    (.impI (live.wk.impE ((GaussianRationalLowCoefficientConvolution.exponent_inside _ _ _
      inside.wk).eqTrans Prf.hyp0)))
  exact (Common.monus_monus_of_le inside).eqSymm.eqTrans
    ((congrMonus (.eqRefl H) addr).eqTrans (Common.monus_monus_of_le hj))

#print axioms padded_letter_live
#print axioms linear_monomial_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
