import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldCode
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Separation
import IPRADerivations.Algebra.FiniteSeries.RootSeparation

/-! Transport an explicit finite-field inverse through the coefficient codes.

The input A can be unreduced. Both the witness and the sum on the
right are normalized before we use equality of their packed words. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open LeanProofs.IPRA.Algebra.FiniteSeries (coeff_unit_one separatedFromOne subst_separatedFromOne separatedPowers subst_separatedPowers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_inverse_read (p F S A x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] packResidueVector p F A ≐ x) (hy : Γ ⊢[PRAAx] lt y (pw p F))
    (inv : Γ ⊢[PRAAx] y ≐ WordField.plus p F one (WordField.mul p F (firstMonicIrreducibleWord p F) x y)) :
    let D := fieldCode p F S y
    let U := unit (monicPacket p F (polynomial p F) S)
    Γ ⊢[PRAAx] packResidueVector p F D ≐ packResidueVector p F
      (sumVector p F U (monicMul p F (polynomial p F) S A D)) := by
  intro D U
  have read := field_code_read p F S y hp hF hy
  refine (read.eqTrans inv).eqTrans (Prf.eqTrans ?_ (field_sum _ _ _ _ hp hF).eqSymm)
  unfold D U
  ipra_rw [field_unit _ _ _ hp hF,field_product _ _ _ _ _ hp hF,hx,read]
    using [WordField.subst_plus,WordField.subst_mul]

theorem field_separated (p F S A x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] packResidueVector p F A ≐ x) (mem : Γ ⊢[PRAAx] WordField.member p F x)
    (ne : Γ ⊢[PRAAx] neg (x ≐ one)) :
    Γ ⊢[PRAAx] separatedFromOne p F (polynomial p F) S A := by
  let y := WordField.separationInverse p F (firstMonicIrreducibleWord p F) x
  have inv := WordField.separation_inverse (WordField.first_valid hp hF) mem ne
  have read := field_inverse_read p F S A x y hp hF hx inv.andE₁.andE₁ inv.andE₂
  refine LeanProofs.IPRA.Algebra.FiniteSeries.separated_from_inverse _ _ _ _ _ (fieldCode p F S y) ?_
  refine monic_eq_of_pack_eq _ _ _ _ hp hF read (field_power_normalized _ _ _ _ _ hp hF) ?_
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans ?_
  exact LeanProofs.IPRA.Algebra.FiniteSeries.sum_congr _ _
    (field_unit_normalized _ _ _ hp hF) (one_product _ _ _ _ _ _ pos)

#print axioms field_inverse_read
#print axioms field_separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
