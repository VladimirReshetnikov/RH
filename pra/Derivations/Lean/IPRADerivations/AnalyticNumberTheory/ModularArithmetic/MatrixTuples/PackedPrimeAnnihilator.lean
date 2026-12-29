import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLineWord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularFlag
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorner
import IPRADerivations.Core.EuclidLemma

/-! # Excluding a proper power annihilator in prime dimension

If j times the degree is the prime dimension and j exceeds one,
the monic base polynomial must be linear. Its evaluation is a
scalar shift. The line and quotient rule out its nilpotence.
This applies directly to an annihilating relation reduced modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t C V F B D W x y k j d z : PTm n} {A U H : PTm 2}

theorem horner_linear_monic (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] lt C (size p m m)) (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) :
    Γ ⊢[PRAAx] horner H p m C z (succ one) ≐ add p m m C (scalarMatrix p m (inst2 H one z)) := by
  have u := le_trans Common.one_le_two hp
  have unit' : Γ ⊢[PRAAx] scalarMatrix p m one ≐ unit p m :=
    ipra_chain [scalarMatrix_succ p m zero, add_eq _ _ _ (scalarMatrix_zero p m) (.eqRefl _),
      add_comm _ _ _ _ u, add_zero u (unit_lt _ u)]
  have init : Γ ⊢[PRAAx] horner H p m C z one ≐ unit p m := by
    refine (horner_succ H p m C z zero).eqTrans ?_
    unfold hornerStep
    ipra_rw [horner_zero,lead,unit',mul_zero _ _ _ _ u] using [subst_mul,subst_add,subst_scalarMatrix]
    exact (add_comm _ _ _ _ u).eqTrans (add_zero u (unit_lt _ u))
  exact (horner_succ H p m C z one).eqTrans
    (add_eq p m m ((mul_eq _ _ _ _ (.eqRefl _) init).eqTrans (mul_unit hp hc)) (.eqRefl _))

theorem no_power_annihilator_of_shifts
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] prime m)
    (hc : Γ ⊢[PRAAx] lt C (size p m m)) (hj : Γ ⊢[PRAAx] le two j)
    (deg : Γ ⊢[PRAAx] m ≐ j*d) (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one)
    (nz : Γ ⊢[PRAAx] neg (matrixPower p m (add p m m C (scalarMatrix p m (inst2 H one z))) j ≐ zero)) :
    Γ ⊢[PRAAx] neg (matrixPower p m (horner H p m C z (succ d)) j ≐ zero) := by
  have e := prime_eq_of_dvd hm hj (dvd_of_multiple deg)
  have hd : Γ ⊢[PRAAx] d ≐ one := Common.mul_cancel_eq (Common.pos_of_one_le (le_trans Common.one_le_two hj))
    (ipra_chain [← deg, ← e, Common.mul_one_right' j])
  ipra_enter [h] with [hd,hp,hc,lead,nz]
  ipra_rw [hd,horner_linear_monic hp hc lead] at h using [subst_matrixPower,subst_horner]
  exact nz.impE h

theorem translated_word_no_power_annihilator
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m)
    (sizeEq : Γ ⊢[PRAAx] m ≐ one+t) (ht : Γ ⊢[PRAAx] le one t)
    (steps : Γ ⊢[PRAAx] lineSteps A U p m t (firstAxis p t) (tailProjection p t) x y k)
    (b : Γ ⊢[PRAAx] lineFlag p m t (firstAxis p t) (tailProjection p t) B D W)
    (hj : Γ ⊢[PRAAx] le two j) (deg : Γ ⊢[PRAAx] m ≐ j*d)
    (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) (next : Γ ⊢[PRAAx] lt (inst2 H one z) p) :
    let C := mul p m m m (matrixWord A p m x k) B
    Γ ⊢[PRAAx] neg (matrixPower p m (horner H p m C z (succ d)) j ≐ zero) := by
  ipra_obtain ⟨hv,v,hf,f⟩ := axis_and_tail hp.andE₁ sizeEq ht
  exact no_power_annihilator_of_shifts hp.andE₁ hm (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁))
    hj deg lead (translated_word_shift_power_ne_zero j hp hv v hf f steps b next)

#print axioms horner_linear_monic
#print axioms no_power_annihilator_of_shifts
#print axioms translated_word_no_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
