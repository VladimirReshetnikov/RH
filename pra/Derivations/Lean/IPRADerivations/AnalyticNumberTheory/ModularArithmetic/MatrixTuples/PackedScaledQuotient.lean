import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerReduction

/-! # Carrying nilpotence through a quotient with denominators

Suppose H maps the source to the target with a section up to a
scalar c, and the target action is scaled by D. A zero kth power on
the source kills c D^k times the kth power on the target. For D=p^b
and c=p^l one additional digit suffices to read the answer modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 22300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m t H J X Y c D k b l : PTm n}

theorem quotient_power_zero (hp : Γ ⊢[PRAAx] le two Q)
    (hh : Γ ⊢[PRAAx] lt H (size Q m t))
    (sectionEq : Γ ⊢[PRAAx] mul Q m t m H J ≐ scalarMatrix Q m c)
    (action : Γ ⊢[PRAAx] mul Q m m t Y H ≐ mul Q m t t H X)
    (nil : Γ ⊢[PRAAx] matrixPower Q t X k ≐ zero) :
    Γ ⊢[PRAAx] mul Q m m m (scalarMatrix Q m c) (matrixPower Q m Y k) ≐ zero := by
  have h := le_trans Common.one_le_two hp
  have kill := ipra_chain [matrixPower_intertwine k hp hh action,
    mul_eq _ _ _ _ (.eqRefl _) nil,mul_zero _ _ _ _ h]
  exact ipra_chain [scalarMatrix_slide_any c hp,
    mul_eq _ _ _ _ (.eqRefl _) sectionEq.eqSymm,← mul_assoc _ _ _ _ _ _ _ h,
    mul_eq _ _ _ _ kill (.eqRefl _),zero_mul_matrix _ _ _ _ h]

theorem scaled_quotient_zero (hp : Γ ⊢[PRAAx] le two Q)
    (hh : Γ ⊢[PRAAx] lt H (size Q m t))
    (sectionEq : Γ ⊢[PRAAx] mul Q m t m H J ≐ scalarMatrix Q m c)
    (action : Γ ⊢[PRAAx] mul Q m m t (mul Q m m m (scalarMatrix Q m D) Y) H ≐ mul Q m t t H X)
    (nil : Γ ⊢[PRAAx] matrixPower Q t X k ≐ zero) :
    Γ ⊢[PRAAx] mul Q m m m (scalarMatrix Q m (c*pw D k)) (matrixPower Q m Y k) ≐ zero :=
  ipra_chain [mul_eq _ _ _ _ (scalarMatrix_mul c _ hp) (.eqRefl _),
    mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp),
    mul_eq _ _ _ _ (.eqRefl _) (matrixPower_scale _ _ _ _ hp).eqSymm,
    quotient_power_zero hp hh sectionEq action nil]

def quotientPrecision (b k l : PTm n) := succ (l+b*k)

ipra_subst quotientPrecision

theorem reduce_scaled_quotient (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] lt H (size (pw p (quotientPrecision b k l)) m t))
    (sectionEq : let q := pw p (quotientPrecision b k l)
      Γ ⊢[PRAAx] mul q m t m H J ≐ scalarMatrix q m (pw p l))
    (action : let q := pw p (quotientPrecision b k l)
      Γ ⊢[PRAAx] mul q m m t (mul q m m m (scalarMatrix q m (pw p b)) Y) H ≐ mul q m t t H X)
    (nil : Γ ⊢[PRAAx] matrixPower (pw p (quotientPrecision b k l)) t X k ≐ zero) :
    Γ ⊢[PRAAx] matrixPower p m (changeBase (pw p (quotientPrecision b k l)) p m m Y) k ≐ zero := by
  have pos : Γ ⊢[PRAAx] le one (quotientPrecision b k l) := Common.one_le_succ _
  have hq := le_trans hp.andE₁ (le_base_pw pos)
  have kill := scaled_quotient_zero hq hh sectionEq action nil
  have eq : Γ ⊢[PRAAx] pw p l * pw (pw p b) k ≐ pw p (l+b*k) := by ipra_pow_eq
  ipra_rw [eq] at kill using [subst_mul,subst_scalarMatrix]
  exact ipra_chain [← changeBase_matrixPower _ _ _ hp.andE₁ hq (Common.dvd_pw p pos),
    cancel_power_scalar hp kill]

#print axioms quotient_power_zero
#print axioms scaled_quotient_zero
#print axioms reduce_scaled_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
