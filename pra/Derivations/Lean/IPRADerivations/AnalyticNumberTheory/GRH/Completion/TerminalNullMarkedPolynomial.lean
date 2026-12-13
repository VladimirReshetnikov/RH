import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedSpacing

/-! The original coefficient buffer may end before the common table.
Extra weights are the lift of the zero Gaussian coefficient. Coordinates
outside the table contribute zero to both vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_outside subst_exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedCoefficients (w : PTm 2) (q L x C d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ inst2 w (var 0) (Syn.shift x) ≐
    integerLift (Syn.shift q) (exponentCoefficient (Syn.shift C) (Syn.shift d) (var 0)))
ipra_subst liftedCoefficients [Syn.subst_shift,Syn.shift_subst]

theorem lifted_coefficient_at (w : PTm 2) (q L x C d j : PTm n)
    (hw : Γ ⊢[PRAAx] liftedCoefficients w q L x C d) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] inst2 w j x ≐ integerLift q (exponentCoefficient C d j) := by
  ipra_elim hw at j with [hj] using [liftedCoefficients,subst_integerLift,subst_exponentCoefficient]

theorem spaced_coefficient_outside (q W L C d l : PTm n)
    (hd : Γ ⊢[PRAAx] lt d L) (miss : Γ ⊢[PRAAx] neg (coefficientSlot W L l)) :
    Γ ⊢[PRAAx] spacedCoefficient q W C d l ≐ zero := by
  unfold spacedCoefficient
  ipra_cases (eq_or_ne (rem l W) zero) as [hit,off] with [hd,miss]
  · ipra_cases (lt_or_le (quo l W) L) as [early,late] with [hit,hd,miss]
    · exact .botE _ (miss.impE (.andI hit early))
    apply mul_eq_zero_of_right
    ipra_rw [exponent_outside C d _ (lt_of_lt_of_le hd late),integer_lift_zero,rem_zero]
      using [subst_integerLift]
  exact mul_eq_zero_of_left (eqb_of_ne off)

theorem spaced_polynomial_at (w f : PTm 2) (q F W L x C d l : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) (hd : Γ ⊢[PRAAx] lt d L)
    (weights : Γ ⊢[PRAAx] liftedCoefficients w q L x C d) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (weightedVector w f q F L x) l ≐ spacedCoefficient q W C d l := by
  ipra_by_cases slot : coefficientSlot W L l with *
  · refine (spaced_inside w f q F W L x l hw fit hf slot).eqTrans ?_
    have read := lifted_coefficient_at w q L x C d _ weights slot.andE₂
    exact (congrAp2 remF read (.eqRefl _)).eqTrans
      ((congrMul (eqb_of_eq slot.andE₁) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  exact (spaced_outside w f q F W L x l hw hl hf slot).eqTrans
    (spaced_coefficient_outside q W L C d l hd slot).eqSymm

theorem spaced_polynomial (w f : PTm 2) (q F W L x C d : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) (hd : Γ ⊢[PRAAx] lt d L)
    (weights : Γ ⊢[PRAAx] liftedCoefficients w q L x C d) :
    Γ ⊢[PRAAx] weightedVector w f q F L x ≐ polynomialVector q F W C d := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hw,fit,hf,hd,weights] using [subst_spaced,subst_liftedCoefficients,
    subst_weightedVector,subst_polynomialVector]
  exact (spaced_polynomial_at w f _ _ _ _ _ _ _ _ hw fit hf hd weights hl).eqTrans
    (polynomial_vector_at _ _ _ _ _ _ hl).eqSymm

#print axioms lifted_coefficient_at
#print axioms spaced_coefficient_outside
#print axioms spaced_polynomial_at
#print axioms spaced_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
