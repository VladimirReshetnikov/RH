import IPRADerivations.Algebra.FiniteFields.SeparableWord
import IPRADerivations.Algebra.FiniteSeries.WordDerivativeDigits
import IPRADerivations.Algebra.FiniteSeries.WordFieldInverse

/-! # A derivative inverse for a prescribed residue field

Both the derivative and its inverse are computed from the defining word.
The inverse is independent of the padding length N. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.FiniteFields (pderiv subst_pderiv pderiv_member)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a f N : PTm n}

def derivativeInverse (p a f : PTm n) :=
  residueWordVector p a (WordField.back p a f (pderiv p a (fullWord p a f)))

ipra_subst derivativeInverse [residueWordVector,subst_digitRows,WordField.subst_back,subst_pderiv,subst_fullWord]

variable [Coefficients] [MonicCoefficients] [PackedMonicCoefficients] [CoordinateCoefficients]
  [ModularCoefficients]

theorem monic_word_seq_derivative_inverse (T : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f) (ha : Γ ⊢[PRAAx] le two a)
    (haN : Γ ⊢[PRAAx] lt a N) :
    let A := monicWordSeq p a f N
    Γ ⊢[PRAAx] coeffMul p a f T (packedDeriv p a f T (basis p a one) (succ a) A)
      (packedEval p a f T (basis p a one) a (derivativeInverse p a f)) ≐ coeffUnit p a f T := by
  intro A
  ipra_rw [packed_deriv_as_eval p a f T (basis p a one) a a A (WordField.pos h) (le_refl a)]
    using [subst_coeffMul]
  exact WordPacket.eval_inverse_digits T h ha (pderiv_member h ha)
    (pack_derivative_sequence (WordField.base h) h.andE₂.andE₂.andE₁ haN)

#print axioms monic_word_seq_derivative_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
