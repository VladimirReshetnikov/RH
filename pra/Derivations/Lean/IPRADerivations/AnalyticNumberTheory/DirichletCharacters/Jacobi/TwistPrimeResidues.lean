import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiCharacter
import IPRADerivations.DiophantineNumberTheory.SecondSupplement
import IPRADerivations.Core.OrderTactics

/-! # The prime residue class used for the real twist -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPrimeResidues

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.UnitInvolution (unit_of_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (rb_of_sign_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.SecondSupplement (two_law)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem class_shape (p : PTm n) (residue : Γ ⊢[PRAAx] rem p (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] p ≐ num 8*quo p (num 8)+num 7 :=
  (div_mod_at (x := p) (.eqRefl (num 8))).andE₁.eqTrans (congrAdd (.eqRefl _) residue)

/-- The half of a number from the twist class is `4q+3`, with the same quotient `q`. -/
theorem half_at_class (p : PTm n) (residue : Γ ⊢[PRAAx] rem p (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] (half p ≐ num 4*quo p (num 8)+num 3) ⋏ (par p ≐ one) := by
  have form : Γ ⊢[PRAAx] p ≐ two*(num 4*quo p (num 8)+num 3)+one :=
    (class_shape p residue).eqTrans (by ipra_ring)
  have small : Γ ⊢[PRAAx] lt (par p) two :=
    lt_congr (Mobius.rem_par p) (.eqRefl _) (div_mod_at (x := p) (.eqRefl two)).andE₂
  exact euclid_unique ((half_par p).eqSymm.eqTrans form) small (le_refl two)

/-- The parity of the half used in the first supplement and reciprocity. -/
theorem half_odd_at_class (p : PTm n) (residue : Γ ⊢[PRAAx] rem p (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] par (half p) ≐ one := by
  have h : Γ ⊢[PRAAx] half p ≐ two*(two*quo p (num 8)+one)+one :=
    (half_at_class p residue).andE₁.eqTrans (by ipra_ring)
  exact (congrAp1 parF h).eqTrans (par_double_succ _)

/-- Both sign parts of the literal Jacobi value of two at a twist prime. -/
theorem two_parts_at_class (p : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (residue : Γ ⊢[PRAAx] rem p (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] (JacobiCharacter.positive p two ≐ one) ⋏ (JacobiCharacter.negative p two ≐ zero) := by
  let q := quo p (num 8)
  let h := num 4*q+num 3
  let t := h*(q+one)
  have halves := half_at_class p residue
  have factor : Γ ⊢[PRAAx] half p*succ (half p) ≐ two*(two*t) :=
    (congrMul halves.andE₁ (congrSucc halves.andE₁)).eqTrans (by dsimp only [t, h, q]; ipra_ring)
  have q2 := Division.quo_eq_mul (.eqRefl two) factor
  have sign := (two_law hp halves.andE₂).eqTrans
    ((congrAp1 parF q2).eqTrans (par_double t))
  have root := rb_of_sign_zero sign
  have lower : Γ ⊢[PRAAx] le (num 7) p :=
    le_of_eq_add ((class_shape p residue).eqTrans (add_comm _ _))
  have twoLt : Γ ⊢[PRAAx] lt two p := lt_of_lt_of_le (by ipra_le 4) lower
  have unit := eqb_of_eq (unit_of_lt hp (Common.pos_of_one_le Common.one_le_two) twoLt)
  have parts := JacobiCharacter.prime_parts p two hp
  rw [inst2_quadP, inst2_quadM] at parts
  exact .andI (parts.andE₁.eqTrans ((congrMul unit root).eqTrans (one_mul one)))
    (parts.andE₂.eqTrans (mul_eq_zero_of_right ((congrMonus (.eqRefl one) root).eqTrans (monus_self one))))

#print axioms half_odd_at_class
#print axioms two_parts_at_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPrimeResidues
