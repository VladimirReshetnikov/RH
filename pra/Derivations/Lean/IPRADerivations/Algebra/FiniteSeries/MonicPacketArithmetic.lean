import IPRADerivations.Algebra.FiniteFields.Words.PacketArithmetic
import IPRADerivations.Algebra.FiniteFields.Words.Power
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection

/-! # Monic products and powers at arbitrary precision

The terms for multiplication and exponentiation on field words still
compute the monic quotient operations over a composite modulus. The
proof uses only the size of the modulus and bounds on the relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteFields (monic_product_code_eq_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthMonicWordMultiplication (reduced_word_product_lt)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {q d R : PTm n}

theorem pack_monic_unit [MonicCoefficients] (S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] packResidueVector q d (coeffUnit q d R S) ≐ one := by
  ipra_rw [MonicCoefficients.unit_basis q d R S hq hd hR] using [subst_packResidueVector]
  unfold MonicBasis.basis
  ipra_rw [pw_zero q] using [subst_packResidueVector,residueWordVector,subst_digitRows]
  exact pack_bounded_word q d _ (le_trans Common.one_le_two hq) (lt_of_lt_of_le hq (le_base_pw hd))

theorem pack_monic_product [PackedMonicCoefficients] (S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] packResidueVector q d (coeffMul q d R S A B) ≐
      WordField.mul q d R (packResidueVector q d A) (packResidueVector q d B) := by
  have read := PackedMonicCoefficients.read_product q d R S A B hq hd hR
  ipra_rw [read,monic_product_code_eq_mul q d R A B hq hR] using
    [subst_packResidueVector,residueWordVector,subst_digitRows]
  exact pack_bounded_word q d _ (le_trans Common.one_le_two hq)
    (reduced_word_product_lt _ _ _ _ _ _ hq hR (WordField.fits d))

theorem pack_monic_power [MonicCoefficients] [PackedMonicCoefficients] (S A k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] packResidueVector q d (coeffPower q d R S A k) ≐
      WordField.power q d R (packResidueVector q d A) k := by
  ipra_induct k using [subst_packResidueVector,subst_coeffPower,WordField.subst_power]
  · ipra_rw [coeff_power_zero,WordField.initial] using [subst_packResidueVector]
    exact pack_monic_unit _ hq hd hR
  · ipra_step [ih] with [hq,hd,hR] using
      [subst_packResidueVector,subst_coeffPower,WordField.subst_power,pw]
    ipra_rw [coeff_power_succ,WordField.advance,pack_monic_product _ _ _ hq hd hR,ih] using
      [subst_packResidueVector,WordField.subst_mul]

#print axioms pack_monic_unit
#print axioms pack_monic_product
#print axioms pack_monic_power

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
