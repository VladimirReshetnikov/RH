import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.Algebra.FiniteSeries.SignedPower
import IPRADerivations.Algebra.FiniteSeries.OppositeSquare

/-! # Ramified lift with a single scalar binomial relation

Choose X^(2I) = −p j² and P = −b X^I, where j b = 1 modulo q.
This gives both the signed association and the exact square P² = −p.
Only the first I coordinates will be read after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedAction (q D I R S B : PTm n) :=
  monicMul q D R S (generatorPower q D R S I) (scalarVector q D (pred q) B)

theorem ramified_signed_action (q p I S j b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (div : Γ ⊢[PRAAx] dvd p q)
    (width : Γ ⊢[PRAAx] le two I) (inv0 : Γ ⊢[PRAAx] rem (j*b) q ≐ one) :
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
    let P := ramifiedAction q D I R S (L b)
    Γ ⊢[PRAAx] signedAction q p D I R S (L u) V P (L j) (L b) ⋏
      monicMul q D R S P P ≐ scalarVector q D (pred q) (L p) := by
  intro D u R L V P
  have pos := le_trans Common.one_le_two hq
  have hi := le_add_right (Γ := Γ) I I
  have dim := le_trans width hi
  have hD := le_trans Common.one_le_two dim
  have hR := weighted_root_lt q p D u pos hD
  have inv := scalar_unit_inverse q D R S j b hq hD hR inv0
  have sq := coeff_opposite_squares q D R S (L j) (L b) hq hD hR inv
  have sign : Γ ⊢[PRAAx] scalarVector q D (pred q) (monicMul q D R S (L j) (L j)) ≐ L u :=
    (scalar_right_congr _ _ _ (scalar_unit_product _ _ _ _ _ _ hq hD hR)).eqTrans (scale_mul _ _ _ _ _ pos)
  have pair : Γ ⊢[PRAAx] monicMul q D R S (L u) V ≐ unit (monicPacket q D R S) :=
    (mul_pair_congr _ _ _ _ sign.eqSymm (.eqRefl _)).eqTrans sq
  have signed := coeff_signed_power q D R S (L j) (L b) (MonicBasis.basis q D one) I hq hD hR inv
  have packet := weighted_packet q p D I S u V hp hq div (le_trans Common.one_le_two width) hi dim pair
  refine .andI (.andI packet (.andI width (.andI signed.andE₁
    (.andI (scalar_unit_fixed _ _ _ _ _ hq hD hR) (.andI inv signed.andE₂))))) ?_
  exact opposite_square q D R S p (MonicBasis.basis q D one) I (L u) V (L b) hq hD hR pair
    (weighted_root_power q p D S u hq dim) (.eqRefl _)

#print axioms ramified_signed_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
