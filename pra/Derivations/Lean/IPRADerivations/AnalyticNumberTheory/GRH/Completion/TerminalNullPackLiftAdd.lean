import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackPower

/-! Reduction of a sum at any positive precision gives addition in the
prescribed field, even when the input coordinates are unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthResidueAdd (sumVector sum_vector_at subst_sumVector)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open TerminalJetResidueProducts (addedCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sum_digit (q p m D X Y l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (mul : Γ ⊢[PRAAx] q ≐ p*m) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] coef p (packResidueVector p D (sumVector q D X Y)) l ≐
      coef p (packResidueVector p D (sumVector p D X Y)) l := by
  have high := (pack_residue_vector_at p D (sumVector q D X Y) l hp hl).eqTrans
    ((congrAp2 remF (sum_vector_at q D X Y l hl) (.eqRefl p)).eqTrans
      (rem_of_multiple_precision q p m _ hq hp mul))
  have low := (pack_residue_vector_at p D (sumVector p D X Y) l hp hl).eqTrans
    ((congrAp2 remF (sum_vector_at p D X Y l hl) (.eqRefl p)).eqTrans
      (rem_rem' _ (Common.pos_of_one_le hp)))
  exact high.eqTrans low.eqSymm

private theorem repack_sum (q p m D X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (mul : Γ ⊢[PRAAx] q ≐ p*m) :
    Γ ⊢[PRAAx] packResidueVector p D (sumVector q D X Y) ≐
      packResidueVector p D (sumVector p D X Y) := by
  refine word_ext hp (pack_residue_vector_lt p D _ hp) (pack_residue_vector_lt p D _ hp) ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have mul' : Δ ⊢[PRAAx] Syn.shift q ≐ Syn.shift p * Syn.shift m := by
    simpa only [Δ,Syn.shift,Fm.shift,Fm.subst_eq,PTm.subst_mul] using (mul.shift.wk :
      Δ ⊢[PRAAx] (q ≐ p*m).shift)
  simpa only [Syn.shift,subst_packResidueVector,subst_sumVector] using
    sum_digit (Syn.shift q) (Syn.shift p) (Syn.shift m) (Syn.shift D) (Syn.shift X)
      (Syn.shift Y) (var 0) (Order.shift_one_le hq).wk (Order.shift_one_le hp).wk mul' Prf.hyp0

theorem pack_lift_add (p D S H X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := liftPacket p D S H
    Γ ⊢[PRAAx] packResidueVector p D (sumVector (modulus P) (width P) X Y) ≐
      WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y) := by
  intro P
  have pos := WordField.pos (WordField.first_valid hp hD)
  have f : Γ ⊢[PRAAx] width P ≐ D := (lift_fields p D S H).andE₂
  have conv : Γ ⊢[PRAAx] sumVector (modulus P) (width P) X Y ≐ sumVector (modulus P) D X Y := by
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (modulus P),f,.eqRefl X,.eqRefl Y]
  ipra_rw [conv] using [subst_packResidueVector]
  refine (repack_sum _ p _ D X Y (lift_positive p D S H hp) pos (lift_multiple p D S H)).eqTrans ?_
  refine pack_added p D X Y _ pos ?_
  unfold addedCoordinates
  ipra_enter [hl]
  exact sum_vector_at _ _ _ _ _ hl

#print axioms pack_lift_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
