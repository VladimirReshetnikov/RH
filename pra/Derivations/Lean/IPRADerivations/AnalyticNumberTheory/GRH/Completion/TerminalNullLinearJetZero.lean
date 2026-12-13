import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetSymmetry

/-! For an exponent outside the homogeneous degree, only vanishing
on the direction side remains. Padding beyond the buffer is automatic. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_outside)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero)
open GaussianRationalHorner (qzero)
open GaussianRationalPolynomialBuffers (zeros)
open RationalGaussianEmbedding (scalarZero)
open RationalGaussianRealPart (real_zero)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pullback_entry_zero (d U K L j : PTm n)
    (z : Γ ⊢[PRAAx] exponentCoefficient K L j ≐ qzero) :
    Γ ⊢[PRAAx] pullbackEntry d U K L j ≐ scalarZero :=
  (multiply_congr (.eqRefl _) ((congrFst z).eqTrans real_zero)).eqTrans (multiply_zero_right _)

theorem dual_entry_off_degree (M t U d H i j K L : PTm n)
    (off : Γ ⊢[PRAAx] neg (totalDegree (degreeCounts (succ d) j U) U ≐ d))
    (z : Γ ⊢[PRAAx] exponentCoefficient K L j ≐ qzero) :
    Γ ⊢[PRAAx] pullbackEntry d U K L j ≐ dualEntry M t U d H i j := by
  have bad : Γ ⊢[PRAAx] homogeneousRow M t U (succ d) H j d ≐
      zeros (succ (d*H)) := sel_zero (eqb_of_ne off)
  unfold dualEntry
  ipra_rw [bad] using [subst_exponentCoefficient]
  exact (pullback_entry_zero _ _ _ _ _ z).eqTrans
    ((congrFst (linear_zero_coefficient _ _)).eqTrans real_zero).eqSymm

theorem pullback_entry_outside (d U K L j : PTm n) (large : Γ ⊢[PRAAx] lt L j) :
    Γ ⊢[PRAAx] pullbackEntry d U K L j ≐ scalarZero :=
  pullback_entry_zero _ _ _ _ _ (exponent_outside _ _ _ large)

#print axioms pullback_entry_zero
#print axioms dual_entry_off_degree
#print axioms pullback_entry_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
