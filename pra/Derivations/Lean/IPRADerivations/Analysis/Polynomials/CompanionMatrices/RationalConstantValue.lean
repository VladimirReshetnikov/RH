import IPRADerivations.Algebra.FiniteSeries.ScalarPowerSupport
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalAffineResidue
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicResidueProduct

/-! # Reading a constant row in a finite algebra

The constant term occupies the last stored slot. After reversal its
residue contributes only to exponent zero, independently of the point. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open RationalArithmetic (select_one select_zero)
open RationalGaussianEmbedding (embed subst_embed scalarZero scalarOne)
open RationalMonicConstant (constant subst_constant)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q m i X a : PTm n}

theorem constant_coefficient (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m)
    (read : Γ ⊢[PRAAx] holds (embed X) q a) :
    Γ ⊢[PRAAx] rem (inst2 rowCoefficient i (pairT q (pairT m (constant X m)))) q ≐
      rem (a * eqb i zero) q := by
  have split : Γ ⊢[PRAAx] m ≐ (slot m i + one) + i :=
    (eq_add_of_le hi).eqTrans (by unfold slot; ipra_ring)
  ipra_rw [row_coefficient_at,row_residue_at,
    RationalMonicConstant.lookup X m _ (slot_range m i hi)] using [subst_residue,subst_embed]
  unfold RationalScalarDiagonal.entry
  ipra_by_cases zi : i ≐ zero with *
  · have hit := (split.eqTrans ((congrAdd (.eqRefl _) zi).eqTrans (add_zero _))).eqSymm
    ipra_rw [eqb_of_eq zi,Common.mul_one_right,select_one _ _ _ (eqb_of_eq hit)]
      using [subst_residue,subst_embed]
    exact read.andE₂
  · have miss : _ ⊢[PRAAx] neg (slot m i + one ≐ m) :=
      .impI (zi.wk.impE (add_left_cancel (split.wk.eqSymm.eqTrans
        (Prf.hyp0.eqSymm.eqTrans (add_zero _).eqSymm))))
    ipra_rw [eqb_of_ne zi,mul_zero,select_zero _ _ _ (eqb_of_ne miss)]
      using [subst_residue,subst_embed]
    exact (natural_scalar_holds zero hq).andE₂

variable [Coefficients] [ModularCoefficients]

theorem constant_row_value (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) (read : Γ ⊢[PRAAx] holds (embed X) q a) :
    Γ ⊢[PRAAx] rowValue q F R S W m (constant X m) ≐ coeffScale q F a (coeffUnit q F R S) := by
  unfold rowValue
  refine (scalar_power_delta_mod (j := zero) F R S W a hq hm ?_).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_zero q F R S W))
  ipra_enter [hi] with [hq,read] using [subst_pairT,subst_constant,subst_holds,subst_embed]
  exact constant_coefficient hq hi read

theorem natural_value (F R S W a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rowValue q F R S W m (constant (fraction a one) m) ≐ coeffScale q F a (coeffUnit q F R S) :=
  constant_row_value F R S W hq hm (natural_scalar_holds a hq)

theorem zero_value (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rowValue q F R S W m (constant scalarZero m) ≐ coeffZero q F :=
  (natural_value F R S W zero hq hm).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _))

theorem one_value {F R : PTm n} (S W : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rowValue q F R S W m (constant scalarOne m) ≐ coeffUnit q F R S :=
  (natural_value F R S W one (le_trans Common.one_le_two hq) hm).eqTrans
    (coeff_unit_one q F R S hq hF hR)

#print axioms constant_coefficient
#print axioms constant_row_value
#print axioms natural_value
#print axioms zero_value
#print axioms one_value

end LeanProofs.IPRA.Analysis.RationalMonicAction
