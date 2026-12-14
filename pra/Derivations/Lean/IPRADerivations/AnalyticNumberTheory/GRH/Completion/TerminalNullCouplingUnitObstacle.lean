import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! The constant coefficient of the monic unit distinguishes p from every
multiple of p² at any precision divisible by p². -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.CrtCoprime (rem_down)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' dvd_of_eq')
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_unit_obstacle (q F R S p W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hd : Γ ⊢[PRAAx] dvd (p*p) q) :
    Γ ⊢[PRAAx] neg (scalarVector q F p (unit (monicPacket q F R S)) ≐ scalarVector q F (p*p) W) := by
  have width := (raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S).andE₂.andE₁
  have digit := (monic_raw_unit_digit_at q F R S zero hq hF hR
    (le_congr (.eqRefl _) width.eqSymm hF)).eqTrans (eqb_of_eq (.eqRefl _))
  have left := (scalar_vector_at q F p (unit (monicPacket q F R S)) zero hF).eqTrans
    (congrAp2 remF ((congrMul (.eqRefl p) digit).eqTrans (Common.mul_one_right p)) (.eqRefl q))
  have right := scalar_vector_at q F (p*p) W zero hF
  have pos := le_trans Common.one_le_two hp.andE₁
  have small := lt_congr (Common.mul_one_right p) (.eqRefl _) (Order.mul_lt_mul_left (a := one) pos hp.andE₁)
  have square := Common.pos_of_one_le (Common.one_le_mul _ _ pos pos)
  have multiple := dvd_of_eq' square (.eqRefl (p*p*entry W zero))
  unfold neg
  ipra_enter [eq] with [left,right,square,hq,hd,multiple,hp,small]
  have same := left.eqSymm.eqTrans ((entry_congr eq (.eqRefl zero)).eqTrans right)
  have div := (rem_down square (Common.pos_of_two_le hq) hd same).eqTrans multiple
  exact le_lt_absurd _ (dvd_le' square div (Common.pos_of_two_le hp.andE₁)) small

#print axioms monic_unit_obstacle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
