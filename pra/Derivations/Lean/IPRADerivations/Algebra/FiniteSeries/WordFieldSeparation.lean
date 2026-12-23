import IPRADerivations.Algebra.FiniteSeries.WordFieldCode
import IPRADerivations.Algebra.FiniteFields.Words.Separation
import IPRADerivations.Algebra.FiniteSeries.RootSeparation

/-! # Transporting a finite field inverse through coefficient codes

For an arbitrary representative A of x, decode the inverse of 1 − x.
The inverse equation compares two normalized coefficients, so equality
of the packed words suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector)

variable [Coefficients] [MonicCoefficients] [PackedMonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {p d R H : PTm n}

theorem field_inverse_read (S A x y : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hx : Γ ⊢[PRAAx] packResidueVector p d A ≐ x) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (inv : Γ ⊢[PRAAx] y ≐ WordField.plus p d one (WordField.mul p d H x y)) :
    let D := fieldCode p d R S y
    let U := coeffUnit p d R S
    Γ ⊢[PRAAx] packResidueVector p d D ≐
      packResidueVector p d (coeffAdd p d U (coeffMul p d R S A D)) := by
  intro D U
  have read := field_code_read S y h rel hy
  refine (read.eqTrans inv).eqTrans (Prf.eqTrans ?_ (pack_sum _ _ (WordField.pos h)).eqSymm)
  unfold D U
  ipra_rw [pack_unit S h rel,pack_product S _ _ h rel,hx,read]
    using [WordField.subst_plus,WordField.subst_mul]

theorem field_separated (S A x : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hx : Γ ⊢[PRAAx] packResidueVector p d A ≐ x) (mem : Γ ⊢[PRAAx] WordField.member p d x)
    (ne : Γ ⊢[PRAAx] neg (x ≐ one)) :
    Γ ⊢[PRAAx] separatedFromOne p d R S A := by
  let y := WordField.separationInverse p d H x
  have inv := WordField.separation_inverse h mem ne
  have read := field_inverse_read S A x y h rel hx inv.andE₁.andE₁ inv.andE₂
  have hp := WordField.base h
  have hd := h.andE₂.andE₁
  have hR := relation_fits h rel
  have pos := WordField.pos h
  refine separated_from_inverse _ _ _ _ _ (fieldCode p d R S y) ?_
  refine equal_coefficients _ _ _ _ pos read (one_fixes_power _ _ _ _ _ _ hp hd hR) ?_
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans ?_
  exact sum_congr _ _ (coeff_unit_one _ _ _ _ hp hd hR) (one_product _ _ _ _ _ _ pos)

#print axioms field_inverse_read
#print axioms field_separated

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
