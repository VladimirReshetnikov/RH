import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentPowers

/-! Each column of the weighted power matrix is the adjusted real part of a Gaussian moment. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalReciprocal (power subst_power power_zero power_succ)
open MinorLift (points subst_points point_at)
open MonomialValue (monomial subst_monomial monomial_canonical digit_at)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalFiniteFubini (column)
open GaussianRationalFubini (column_entry)
open TerminalJetChain (first first_at sum_eq)
open RationalGaussianRealPart (realBody real_sum)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_column (d F Q m b h : PTm 1) (E : PTm 2) (j x : PTm n) :
    let N := pw (inst1 m x) (inst1 Q x)
    let z := MinorMoment.moment (inst1 d x) (inst1 F x) (inst1 Q x) (inst1 m x)
      (inst1 b x) (inst2 E j x)
    Γ ⊢[PRAAx] column (first (adjusted d F Q h) (powers Q m b E)) j N x ≐
      multiply (inst1 h x) (fstT z) := by
  intro N z
  let y := MinorMoment.data (inst1 d x) (inst1 F x) (inst1 Q x) (inst1 m x)
    (inst1 b x) (inst2 E j x)
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) (real_sum _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (sum_homogeneous (realBody MinorMoment.termBody) N (inst1 h x) y)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hu] using [y,MinorMoment.subst_data,subst_pairT,subst_inst1,subst_inst2]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
  rw [first_at,adjusted_read,powers_at]
  exact (multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (real_moment_term _ _ _ _ _ _ _).eqSymm)

#print axioms power_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
