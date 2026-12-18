import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactors
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEnclosures

/-! # Compute the signed logarithm row of a regular rational family

At the chosen common scale each computed entry is at most two
numerator units above any valid logarithmic price. The error is
independent of the size of the numerator and denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalNormalForm (denominator_positive)
open RationalProductValues (regular)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)} {f : PTm 2} {u D m : PTm 1}

def factorEnclosure (f : PTm 2) (u D : PTm 1) :=
  let x := inst2 f (var 0) (Syn.shift u)
  let a := zabs (numeratorOf x)
  let b := denominatorOf x
  Enclosure.atPrecision a b (Syn.shift D) (exponentBound a b)

def factorRow (f : PTm 2) (u D : PTm 1) : ZB :=
  let e := factorEnclosure f u D
  ⟨e.price.pos,e.price.neg⟩

theorem factorRow_read (f : PTm 2) (u D : PTm 1) :
    (factorRow f u D).val (var 0 : PTm 2) (var 1) = (factorEnclosure f u D).price := by
  simp only [ZB.val,factorRow,inst2_vars]

theorem scalarFactors_of_regular (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] regular f m u) :
    Γ ⊢[PRAAx] scalarFactors f (factorRow f u D) m u D (var 0) := by
  unfold scalarFactors
  ipra_enter [hi] with [hd]
  rw [factorRow_read]
  exact under_rounded _ (h.allOpen.wk.impE hi) (denominator_positive _) hd

theorem factorRow_le {A : ZB} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] scalarFactors f A m u D (var 0)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      zle ((factorRow f u D).val (var 0) (var 1)) (A.val (var 0) (var 1) + ZT.ofNat two)) := by
  ipra_enter [hi] with [hd]
  have a := h.allOpen.wk.impE hi
  rw [factorRow_read]
  have b := Enclosure.of_ratio hd a.andE₁.andE₁ a.andE₁.andE₂ (le_refl _)
  exact Enclosure.price_bound hd b a

#print axioms scalarFactors_of_regular
#print axioms factorRow_le

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
