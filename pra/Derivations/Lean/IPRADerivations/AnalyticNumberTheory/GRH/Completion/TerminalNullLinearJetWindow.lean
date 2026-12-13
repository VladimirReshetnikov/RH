import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetPrefix

/-! The bounded coefficient identity suffices for induction.
Every coefficient above its bound vanishes on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient data subst_data)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalLowCoefficientConvolution (exponent_outside)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledWindow (A P d c : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
    exponentCoefficient (Syn.shift A) (Syn.shift d) (var 0) ≐
      qmul (Syn.shift c) (exponentCoefficient (Syn.shift P) (Syn.shift d) (var 0)))
ipra_subst scaledWindow [Syn.shift_subst,Syn.subst_shift]

theorem scaled_window_at (A P d c j : PTm n) (h : Γ ⊢[PRAAx] scaledWindow A P d c) :
    Γ ⊢[PRAAx] exponentCoefficient A d j ≐ qmul c (exponentCoefficient P d j) := by
  ipra_cases (lt_or_le d j) as [out,inside] with [h]
  · exact (exponent_outside _ _ _ out).eqTrans
      ((qmul_congr (.eqRefl _) (exponent_outside _ _ _ out)).eqTrans (qmul_zero_right _)).eqSymm
  have read := h.allE j
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,PTm.subst_succ,subst_exponentCoefficient,
    subst_qmul,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at read
  exact read.impE (Order.lt_succ_of_le inside)

theorem scaled_window_all (A P d c : PTm n) (h : Γ ⊢[PRAAx] scaledWindow A P d c) :
    Γ ⊢[PRAAx] scaledCoefficients A P d c := by
  unfold scaledCoefficients
  ipra_enter [] with [h] using [subst_scaledWindow,subst_exponentCoefficient,subst_qmul]
  exact scaled_window_at _ _ _ _ _ h

theorem divided_factor_coefficients (M m b H A i : PTm n) :
    Γ ⊢[PRAAx] scaledCoefficients (dividedPower M m b H A i) (linearPower M m b H A i)
      (entry A i * H) (reciprocalWeight (fact (entry A i))) := by
  unfold scaledCoefficients
  ipra_enter [] using [subst_dividedPower,subst_linearPower,subst_entry,subst_reciprocalWeight,
    fact,subst_exponentCoefficient,subst_qmul]
  exact linear_scaled_coefficient _ _ _ _ (GaussianRationalPolynomialPowers.power_length _ _ _)

#print axioms scaled_window_at
#print axioms scaled_window_all
#print axioms divided_factor_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
