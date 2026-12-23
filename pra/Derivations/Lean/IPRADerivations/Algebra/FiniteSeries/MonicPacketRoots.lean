import IPRADerivations.Algebra.FiniteSeries.WordFieldSquare
import IPRADerivations.Algebra.FiniteSeries.RootPowers

/-! # Reading lifted roots in the monic word basis

A prescribed residue coefficient code gives agreement of the packed
digits. Periods, squares and inverses are read at the full precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (pack_project)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement subst_primeWordAgreement)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q d R S H A B T m δ : PTm n}

theorem monic_inverse_of_period (hm : Γ ⊢[PRAAx] le one m)
    (period : Γ ⊢[PRAAx] WordField.power q d R A m ≐ one) :
    Γ ⊢[PRAAx] WordField.mul q d R (WordField.power q d R A (pred m)) A ≐ one := by
  ipra_rw [Common.pos_of_one_le hm,WordField.advance] at period using [WordField.subst_power]
  exact period

variable [Coefficients] [MonicCoefficients] [PackedMonicCoefficients]

theorem pack_field_agreement [CoordinateCoefficients] (U X x : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (hq : Γ ⊢[PRAAx] le one q)
    (div : Γ ⊢[PRAAx] dvd p q) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (red : Γ ⊢[PRAAx] coeffScale p d one X ≐ coeffScale p d one (fieldCode p d H U x)) :
    Γ ⊢[PRAAx] primeWordAgreement q p d (packResidueVector q d X) x := by
  have fixed : Γ ⊢[PRAAx] coeffScale p d one (fieldCode p d H U x) ≐ fieldCode p d H U x :=
    one_fixes_power _ _ _ _ _ _ (WordField.base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  have proj := red.eqTrans fixed
  rw [CoordinateCoefficients.coordinate_scale] at proj
  have e := pack_project p q d d X (WordField.pos h) hq div (le_refl _)
  dsimp only at e
  ipra_rw [proj,field_code_read U x h (.eqRefl H) hx] at e using
    [subst_primeWordAgreement,subst_packResidueVector]
  exact e

theorem pack_monic_period (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] lt R (pw q d))
    (period : Γ ⊢[PRAAx] coeffPower q d R S A m ≐ coeffUnit q d R S) :
    Γ ⊢[PRAAx] WordField.power q d R (packResidueVector q d A) m ≐ one := by
  refine (pack_monic_power S A m hq hd hR).eqSymm.eqTrans ?_
  ipra_rw [period] using [subst_packResidueVector]
  exact pack_monic_unit S hq hd hR

theorem pack_monic_power_rem (i : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d))
    (period : Γ ⊢[PRAAx] coeffPower q d R S A m ≐ coeffUnit q d R S) :
    Γ ⊢[PRAAx] WordField.power q d R (packResidueVector q d A) i ≐
      WordField.power q d R (packResidueVector q d A) (rem i m) := by
  refine (pack_monic_power S A i hq hd hR).eqSymm.eqTrans ?_
  ipra_rw [root_power_rem _ _ _ _ _ _ i period] using [subst_packResidueVector]
  exact pack_monic_power S A _ hq hd hR

theorem pack_monic_inverse (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] lt R (pw q d))
    (inv : Γ ⊢[PRAAx] coeffMul q d R S B T ≐ coeffUnit q d R S) :
    Γ ⊢[PRAAx] WordField.mul q d R (packResidueVector q d B) (packResidueVector q d T) ≐ one := by
  refine (pack_monic_product S B T hq hd hR).eqSymm.eqTrans ?_
  ipra_rw [inv] using [subst_packResidueVector]
  exact pack_monic_unit S hq hd hR

omit [MonicCoefficients] in
theorem pack_monic_square [ModularCoefficients] [CoordinateCoefficients]
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d))
    (sq : Γ ⊢[PRAAx] coeffMul q d R S B B ≐ coeffNeg q d (coeffScale q d δ (basis q d zero))) :
    Γ ⊢[PRAAx] WordField.mul q d R (packResidueVector q d B) (packResidueVector q d B) ≐
      rem (pred q * δ) q := by
  refine (pack_monic_product S B B hq hd hR).eqSymm.eqTrans ?_
  unfold coeffNeg at sq
  ipra_rw [sq,scale_mul _ _ _ _ _ (le_trans Common.one_le_two hq)] using [subst_packResidueVector]
  exact pack_constant _ hq hd

#print axioms monic_inverse_of_period
#print axioms pack_field_agreement
#print axioms pack_monic_period
#print axioms pack_monic_power_rem
#print axioms pack_monic_inverse
#print axioms pack_monic_square

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
