import IPRADerivations.Algebra.FiniteFields.InertScalarSquare
import IPRADerivations.Algebra.FiniteSeries.WordFieldCode
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift

/-! # Square roots and derivative data in a monic residue field

Read the square, inverse and Frobenius equations through the same
code as the separated roots of unity. No second extension is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (pack_bounded_word)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis constant_word)
open LeanProofs.IPRA.Algebra.FiniteFields
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit twice_half_mod)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p d R H δ : PTm n}

def fieldSquare (p d R H S δ : PTm n) :=
  fieldCode p d R S (scalarRoot p d H (rem (pred p * δ) p))

def fieldSquareInv (p d R H S δ : PTm n) :=
  fieldCode p d R S (scalarRootInv p d H (rem (pred p * δ) p))

omit [Coefficients] in
ipra_subst fieldSquare [subst_fieldCode,subst_scalarRoot,rem]
omit [Coefficients] in
ipra_subst fieldSquareInv [subst_fieldCode,subst_scalarRootInv,rem]

variable [ModularCoefficients] [CoordinateCoefficients]

theorem pack_constant (a : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] packResidueVector p d (coeffScale p d a (basis p d zero)) ≐ rem a p := by
  have pos := le_trans Common.one_le_two hp
  have fit := (div_mod_at (x := a) (Common.pos_of_one_le pos)).andE₂
  ipra_rw [coeff_scale_rem _ _ _ _ pos] using [subst_packResidueVector]
  rw [CoordinateCoefficients.coordinate_scale]
  ipra_rw [← constant_word p d _ hp fit] using [subst_packResidueVector]
  exact pack_bounded_word p d _ pos (lt_of_lt_of_le fit (le_base_pw hd))

variable [MonicCoefficients] [PackedMonicCoefficients]

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem field_code_product (S x y : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) :
    Γ ⊢[PRAAx] packResidueVector p d
      (coeffMul p d R S (fieldCode p d R S x) (fieldCode p d R S y)) ≐ WordField.mul p d H x y := by
  refine (pack_product S _ _ h rel).eqTrans ?_
  ipra_rw [field_code_read S x h rel hx,field_code_read S y h rel hy] using [WordField.subst_mul]

theorem field_square (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two d)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let b := fieldSquare p d R H S δ
    let t := fieldSquareInv p d R H S δ
    Γ ⊢[PRAAx] rem (two * halfUnit p) p ≐ one ⋏
      coeffMul p d R S b b ≐ coeffNeg p d (coeffScale p d δ (basis p d zero)) ⋏
      coeffMul p d R S b t ≐ coeffUnit p d R S := by
  have hp := WordField.base h
  have pos := WordField.pos h
  have hd := h.andE₂.andE₁
  have pair := inert_square_pair h odd even miss
  have hb := pair.andE₁.andE₁
  have ht := pair.andE₂.andE₁.andE₁
  have sq := (field_code_product S _ _ h rel hb hb).eqTrans pair.andE₂.andE₂.andE₁
  have inv := (field_code_product S _ _ h rel hb ht).eqTrans pair.andE₂.andE₂.andE₂.andE₁
  have twoInv := (twice_half_mod p pos odd).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le pos) (show Γ ⊢[PRAAx] lt one p from hp)).andE₂
  refine .andI twoInv (.andI ?_ (equal_coefficients p d _ _ pos
    (inv.eqTrans (pack_unit S h rel).eqSymm) (one_product _ _ _ _ _ _ pos)
    (coeff_unit_one _ _ _ _ hp hd (relation_fits h rel))))
  refine equal_coefficients p d _ _ pos (sq.eqTrans (Prf.eqSymm ?_))
    (one_product _ _ _ _ _ _ pos) (coeff_neg_red _ _ _ pos)
  unfold coeffNeg
  ipra_rw [scale_mul _ _ _ _ _ pos] using [subst_packResidueVector]
  exact pack_constant _ hp hd

theorem field_square_conjugate (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two d)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let b := fieldSquare p d R H S δ
    Γ ⊢[PRAAx] coeffAdd p d b (coeffPower p d R S b p) ≐ coeffZero p d := by
  have hp := WordField.base h
  have pos := WordField.pos h
  have hd := h.andE₂.andE₁
  have hr := relation_fits h rel
  have pair := inert_square_pair h odd even miss
  have hb := pair.andE₁.andE₁
  intro b
  unfold b fieldSquare
  refine Prf.eqTrans ?_ (coeff_scale_zero p d (basis p d zero) pos)
  refine equal_coefficients p d _ _ pos ?_
    (coeff_scale_one_add _ _ _ _ pos (one_fixes_power _ _ _ _ _ _ hp hd hr)
      (one_fixes_power _ _ _ _ _ _ hp hd hr)) (coeff_scale_one_scale _ _ _ _ pos)
  refine (pack_sum _ _ pos).eqTrans (Prf.eqTrans ?_
    ((pack_constant zero hp hd).eqTrans (rem_zero p)).eqSymm)
  ipra_rw [field_code_power S _ p h rel hb,field_code_read S _ h rel hb] using [WordField.subst_plus]
  exact pair.andE₂.andE₂.andE₂.andE₂

#print axioms pack_constant
#print axioms field_code_product
#print axioms field_square
#print axioms field_square_conjugate

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
