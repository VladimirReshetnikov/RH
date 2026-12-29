import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrimeAnnihilator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarResidue
import IPRADerivations.Foundations.DivisionBounds

/-! # A local line test for an annihilator at a larger modulus

Reduce modulo a prime divisor and restrict to a split frame in which
the action is a translated word. In prime dimension this rules out
annihilation at the original modulus by a proper power of total degree
equal to that dimension. Only the leading coefficient is normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m t C V F B D W x y k j d z : PTm n} {A U H : PTm 2}

theorem lineFlag_no_power_annihilator {U' : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m)
    (hv : Γ ⊢[PRAAx] lt V (size p m one)) (v : Γ ⊢[PRAAx] neg (V ≐ zero))
    (hf : Γ ⊢[PRAAx] lt F (size p t m)) (f : Γ ⊢[PRAAx] neg (F ≐ zero))
    (flag : Γ ⊢[PRAAx] lineFlag p m t V F C zero U')
    (hc : Γ ⊢[PRAAx] lt C (size p m m)) (hj : Γ ⊢[PRAAx] le two j)
    (deg : Γ ⊢[PRAAx] m ≐ j*d) (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) :
    Γ ⊢[PRAAx] neg (matrixPower p m (horner H p m C z (succ d)) j ≐ zero) := by
  refine no_power_annihilator_of_shifts hp.andE₁ hm hc hj deg lead ?_
  ipra_rw [scalarMatrix_rem m (inst2 H one z) hp.andE₁] using [subst_matrixPower,subst_add]
  exact lineFlag_shift_power_ne_zero j hp hv v hf f flag hc
    (rem_lt _ p (le_trans Common.one_le_two hp.andE₁))

theorem reduced_word_no_power_annihilator {M R L : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m)
    (hQ : Γ ⊢[PRAAx] le two Q) (h : Γ ⊢[PRAAx] dvd p Q)
    (sizeEq : Γ ⊢[PRAAx] m ≐ one+t) (ht : Γ ⊢[PRAAx] le one t)
    (steps : Γ ⊢[PRAAx] lineSteps A U p m t (firstAxis p t) (tailProjection p t) x y k)
    (b : Γ ⊢[PRAAx] lineFlag p m t (firstAxis p t) (tailProjection p t) B D W)
    (hr : Γ ⊢[PRAAx] lt R (size p M m)) (inv : Γ ⊢[PRAAx] mul p m M m L R ≐ unit p m)
    (action : let Y := mul p m m m (matrixWord A p m x k) B
      Γ ⊢[PRAAx] mul p M M m (changeBase Q p M M C) R ≐ mul p M m m R Y)
    (hj : Γ ⊢[PRAAx] le two j) (deg : Γ ⊢[PRAAx] m ≐ j*d)
    (lead : Γ ⊢[PRAAx] inst2 H zero z ≐ one) :
    Γ ⊢[PRAAx] neg (matrixPower Q M (horner H Q M C z (succ d)) j ≐ zero) := by
  ipra_obtain ⟨hv,v,hf,f⟩ := axis_and_tail hp.andE₁ sizeEq ht
  have flag := lineFlag_zero_left hp.andE₁ (lineFlag_word hp.andE₁ steps) b
  have nz := lineFlag_no_power_annihilator hp hm hv v hf f flag
    (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) hj deg lead
  ipra_enter [kill] with [hp,hQ,h,hr,inv,action,nz]
  exact nz.impE (restrict_power_annihilator hp.andE₁ hr inv action
    (reduce_power_annihilator hp.andE₁ hQ h (.eqRefl _) kill))

#print axioms lineFlag_no_power_annihilator
#print axioms reduced_word_no_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
