import IPRADerivations.Algebra.FiniteFields.Words.PacketArithmetic
import IPRADerivations.Algebra.FiniteFields.Words.Power
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection

/-! # Evaluating monic coefficients in a finite field

The relation R used by the coefficients and the word H used by the
field may be different terms, provided iPRA proves their equality.
No normalization hypothesis is needed on the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteFields (pack_sum_vector monic_product_code_eq_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d R H : PTm n}

theorem relation_fits (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] lt R (pw p d) :=
  lt_congr rel.eqSymm (.eqRefl _) h.andE₂.andE₂.andE₁

variable [Coefficients]

theorem pack_unit [MonicCoefficients] (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffUnit p d R S) ≐ one := by
  have unit := MonicCoefficients.unit_basis p d R S (WordField.base h) h.andE₂.andE₁
    (relation_fits h rel)
  ipra_rw [unit] using [subst_packResidueVector]
  unfold MonicBasis.basis
  ipra_rw [pw_zero p] using [subst_packResidueVector,residueWordVector,subst_digitRows]
  exact pack_bounded_word p d _ (WordField.pos h) (WordField.identity h).andE₁

theorem pack_sum [CoordinateCoefficients] (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffAdd p d A B) ≐
      WordField.plus p d (packResidueVector p d A) (packResidueVector p d B) := by
  rw [CoordinateCoefficients.coordinate_add]
  exact pack_sum_vector p d A B hp

theorem pack_product [PackedMonicCoefficients] (S A B : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffMul p d R S A B) ≐
      WordField.mul p d H (packResidueVector p d A) (packResidueVector p d B) := by
  have hp := WordField.base h
  have hR := relation_fits h rel
  have read := PackedMonicCoefficients.read_product p d R S A B hp h.andE₂.andE₁ hR
  ipra_rw [read,monic_product_code_eq_mul p d R A B hp hR,rel] using
    [subst_packResidueVector,residueWordVector,subst_digitRows,WordField.subst_mul]
  exact pack_bounded_word p d _ (WordField.pos h) (WordField.bound h _ _)

theorem pack_power [MonicCoefficients] [PackedMonicCoefficients] (S A k : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffPower p d R S A k) ≐
      WordField.power p d H (packResidueVector p d A) k := by
  ipra_induct k using [subst_packResidueVector,subst_coeffPower,WordField.subst_power]
  · ipra_rw [coeff_power_zero,WordField.initial] using [subst_packResidueVector]
    exact pack_unit _ h rel
  · ipra_step [ih] with [h,rel] using
      [subst_packResidueVector,subst_coeffPower,WordField.subst_power,WordField.subst_valid]
    ipra_rw [coeff_power_succ,WordField.advance,pack_product _ _ _ h rel,ih] using
      [subst_packResidueVector,WordField.subst_mul]

#print axioms relation_fits
#print axioms pack_unit
#print axioms pack_sum
#print axioms pack_product
#print axioms pack_power

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
