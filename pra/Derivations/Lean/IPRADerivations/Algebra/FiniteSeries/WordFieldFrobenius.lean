import IPRADerivations.Algebra.FiniteFields.Words.Fermat
import IPRADerivations.Algebra.FiniteSeries.TowerRoot
import IPRADerivations.Algebra.FiniteSeries.WordFieldCode

/-! # The full Frobenius period of a monic residue field

Fermat's equation for packed words gives equality of vectors when the
input is reduced. In particular the degree-d generator is fixed by
the d-fold Frobenius for d ≥ 2. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (pack_residue_vector_lt)

variable [Coefficients] [CoordinateCoefficients] [MonicCoefficients] [PackedMonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {p d R H X : PTm n}

theorem field_frobenius_fixed (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (red : Γ ⊢[PRAAx] coeffScale p d one X ≐ X) :
    Γ ⊢[PRAAx] coeffPower p d R S X (pw p d) ≐ X := by
  have hp := WordField.pos h
  exact equal_coefficients p d _ _ hp
    ((pack_power S X (pw p d) h rel).eqTrans (WordField.fixed h (pack_residue_vector_lt p d X hp)))
    (one_fixes_power _ _ _ _ _ _ (WordField.base h) h.andE₂.andE₁ (relation_fits h rel)) red

theorem generator_frobenius_fixed [ModularCoefficients] (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] coeffPower p d H S (basis p d one) (pw p d) ≐ basis p d one :=
  field_frobenius_fixed S h (.eqRefl H)
    (generator_reduced p d H S (WordField.base h) hd h.andE₂.andE₂.andE₁)

#print axioms field_frobenius_fixed
#print axioms generator_frobenius_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
