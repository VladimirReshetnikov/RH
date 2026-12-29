import IPRADerivations.Core.Chain
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.LinearCombination

/-! # Conjugate roots of a quadratic of trace one

If d+1 = 4c, a square root of −d gives both roots of X² − X + c
at an odd modulus. Their natural representatives require no subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M H z : PTm n}

def positive (H z : PTm n) := H*(one+z)
def negative (M H z : PTm n) := H*(one+pred M*z)

ipra_subst positive
ipra_subst negative

theorem conjugate_sum (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] two*H ≐ M+one) (z : PTm n) :
    Γ ⊢[PRAAx] rem (positive H z + negative M H z) M ≐ rem one M := by
  have e : Γ ⊢[PRAAx] positive H z + negative M H z ≐ one + M*(one+H*z) := by
    unfold positive negative
    ipra_lc natEq h - 𝔞 H * 𝔞 z * natEq u
  exact (congrAp2 remF e (.eqRefl _)).eqTrans (Division.div_mod_add_mul u).andE₂

theorem conjugate_difference (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] two*H ≐ M+one) (z : PTm n) :
    Γ ⊢[PRAAx] rem (positive H z) M ≐ rem (negative M H z + z) M := by
  refine rem_eq_of_eq (k₁ := H*z) (k₂ := z) u ?_
  unfold positive negative
  ipra_lc 𝔞 z * natEq h + 𝔞 H * 𝔞 z * natEq u

theorem conjugate_product {d c : PTm n} (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] two*H ≐ M+one)
    (r : Γ ⊢[PRAAx] dvd M (z*z+d)) :
    Γ ⊢[PRAAx] rem (positive H z * negative M H z) M ≐ rem (c) M := by
  refine rem_eq_of_eq (k₁ := H*H*quo (z*z+d) M)
    (k₂ := H*H*(z+z*z)+c*(M+two)) u ?_
  unfold positive negative
  ipra_lc - 𝔞 H * 𝔞 H * natEq (eq_of_dvd' u r) -
    𝔞 H * 𝔞 H * 𝔞 (z+z*z) * natEq u +
    𝔞 c * 𝔞 (two*H+(M+one)) * natEq h + 𝔞 H * 𝔞 H * natEq disc

theorem root_of_conjugates {d c : PTm n} (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (u : Γ ⊢[PRAAx] M ≐ succ (pred M)) (h : Γ ⊢[PRAAx] two*H ≐ M+one)
    (r : Γ ⊢[PRAAx] dvd M (z*z+d)) :
    let w := positive H z
    Γ ⊢[PRAAx] rem (w*w+c) M ≐ rem w M := by
  intro w
  have prod := conjugate_product disc u h r
  have sum := conjugate_sum u h z
  exact ipra_chain [rem_add_congr u (.eqRefl _) prod.eqSymm,
    ← rem_of_eq (mul_add w w (negative M H z)),rem_mul_congr2 u (.eqRefl _) sum,
    rem_of_eq (Common.mul_one_right w)]

#print axioms conjugate_sum
#print axioms conjugate_difference
#print axioms conjugate_product
#print axioms root_of_conjugates

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticNewton
