import IPRADerivations.Algebra.FiniteFields.Words.Translation
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.OccurrenceScale
import IPRADerivations.Algebra.FiniteSeries.WordFieldCode

/-! # Inverting a polynomial value from its residue digits

At the distinguished generator, a length-d polynomial evaluates to
its normalized coefficient vector. The digits of the inverse field word
therefore give a polynomial whose value is the inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (pack_bounded_word project_eq_of_pack_eq)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthSelectedDeterminant (residueWordVector)

variable [Coefficients] [MonicCoefficients] [PackedMonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {p d H A x : PTm n}

theorem eval_inverse_digits (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (hd : Γ ⊢[PRAAx] le two d)
    (mem : Γ ⊢[PRAAx] WordField.member p d x)
    (read : Γ ⊢[PRAAx] packResidueVector p d A ≐ x) :
    let s := residueWordVector p d (WordField.back p d H x)
    Γ ⊢[PRAAx] coeffMul p d H S (packedEval p d H S (basis p d one) d A)
      (packedEval p d H S (basis p d one) d s) ≐ coeffUnit p d H S := by
  intro s
  have hp := WordField.base h
  have pos := WordField.pos h
  have hd1 := h.andE₂.andE₁
  have hf := h.andE₂.andE₂.andE₁
  have hs := pack_bounded_word p d _ pos (WordField.back_mem h mem).andE₁
  have prod := pack_product S s A h (.eqRefl H)
  dsimp only [s] at prod
  ipra_rw [hs,read,WordField.back_mul h mem] at prod using [WordField.subst_mul]
  have eq := prod.eqTrans (pack_unit S h (.eqRefl H)).eqSymm
  refine (mul_pair_congr p d H S
    (MonicCoefficients.monic_eval_self p d H S A hp hd hf)
    (MonicCoefficients.monic_eval_self p d H S s hp hd hf)).eqTrans ?_
  refine (mul_normalized_pair p d H S s A pos hd1).eqTrans ?_
  refine Prf.eqTrans ?_ (coeff_unit_one p d H S hp hd1 hf)
  simp only [CoordinateCoefficients.coordinate_scale]
  exact project_eq_of_pack_eq p d d _ _ pos (le_refl d) eq

#print axioms eval_inverse_digits

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
