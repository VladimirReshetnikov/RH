import IPRADerivations.Algebra.FiniteSeries.WordFieldEvaluation
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Normalized coefficient codes for finite field elements

Raising the decoded vector to power one normalizes the vector,
even if its entries outside the live range use a different encoding.
Periodicity can then be read back as equality of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (eq_of_pack_eq pack_bounded_word)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fieldCode (p d R S x : PTm n) :=
  coeffPower p d R S (residueWordVector p d x) one
omit [Coefficients] in
ipra_subst fieldCode [subst_coeffPower,residueWordVector,subst_digitRows]

theorem equal_coefficients [CoordinateCoefficients] (p d X Y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (eq : Γ ⊢[PRAAx] packResidueVector p d X ≐ packResidueVector p d Y)
    (hx : Γ ⊢[PRAAx] coeffScale p d one X ≐ X) (hy : Γ ⊢[PRAAx] coeffScale p d one Y ≐ Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  rw [CoordinateCoefficients.coordinate_scale] at hx hy
  exact eq_of_pack_eq p d X Y hp eq hx hy

variable [MonicCoefficients] [PackedMonicCoefficients] {p d R H : PTm n}

theorem field_code_read (S x : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] packResidueVector p d (fieldCode p d R S x) ≐ x := by
  refine (pack_power S (residueWordVector p d x) one h rel).eqTrans ?_
  ipra_rw [pack_bounded_word _ _ _ (WordField.pos h) hx] using [WordField.subst_power]
  exact WordField.at_one h hx

theorem field_code_power (S x k : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffPower p d R S (fieldCode p d R S x) k) ≐
      WordField.power p d H x k := by
  refine (pack_power S _ k h rel).eqTrans ?_
  ipra_rw [field_code_read S x h rel hx] using [WordField.subst_power]

theorem field_code_period [CoordinateCoefficients] (S x m : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (period : Γ ⊢[PRAAx] WordField.power p d H x m ≐ one) :
    Γ ⊢[PRAAx] coeffPower p d R S (fieldCode p d R S x) m ≐ coeffUnit p d R S := by
  have hp := WordField.base h
  have hd := h.andE₂.andE₁
  have hR := relation_fits h rel
  exact equal_coefficients p d _ _ (WordField.pos h)
    ((field_code_power S x m h rel hx).eqTrans (period.eqTrans (pack_unit S h rel).eqSymm))
    (one_fixes_power _ _ _ _ _ _ hp hd hR) (coeff_unit_one _ _ _ _ hp hd hR)

#print axioms equal_coefficients
#print axioms field_code_read
#print axioms field_code_power
#print axioms field_code_period

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
