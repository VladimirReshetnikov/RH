import IPRADerivations.Algebra.FiniteSeries.MonicPacketArithmetic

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
open LeanProofs.IPRA.Algebra.FiniteFields (pack_sum_vector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d R H : PTm n}

theorem relation_fits (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] lt R (pw p d) :=
  lt_congr rel.eqSymm (.eqRefl _) h.andE₂.andE₂.andE₁

variable [Coefficients]

theorem pack_unit [MonicCoefficients] (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffUnit p d R S) ≐ one :=
  pack_monic_unit S (WordField.base h) h.andE₂.andE₁ (relation_fits h rel)

theorem pack_sum [CoordinateCoefficients] (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffAdd p d A B) ≐
      WordField.plus p d (packResidueVector p d A) (packResidueVector p d B) := by
  rw [CoordinateCoefficients.coordinate_add]
  exact pack_sum_vector p d A B hp

theorem pack_product [PackedMonicCoefficients] (S A B : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffMul p d R S A B) ≐
      WordField.mul p d H (packResidueVector p d A) (packResidueVector p d B) := by
  refine (pack_monic_product S A B (WordField.base h) h.andE₂.andE₁ (relation_fits h rel)).eqTrans ?_
  ipra_rw [rel] using [WordField.subst_mul]

theorem pack_power [MonicCoefficients] [PackedMonicCoefficients] (S A k : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffPower p d R S A k) ≐
      WordField.power p d H (packResidueVector p d A) k := by
  refine (pack_monic_power S A k (WordField.base h) h.andE₂.andE₁ (relation_fits h rel)).eqTrans ?_
  ipra_rw [rel] using [WordField.subst_power]

#print axioms relation_fits
#print axioms pack_unit
#print axioms pack_sum
#print axioms pack_product
#print axioms pack_power

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
