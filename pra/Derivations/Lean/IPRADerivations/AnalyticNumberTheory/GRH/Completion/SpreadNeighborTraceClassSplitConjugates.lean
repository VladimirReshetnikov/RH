import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitNewton

/-! The two quadratic conjugates of (1+√(−9239))/2 in an odd residue ring. Keep natural representatives and certify their trace, product and difference without signed subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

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

theorem conjugate_product (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (h : Γ ⊢[PRAAx] two*H ≐ M+one)
    (r : Γ ⊢[PRAAx] dvd M (z*z+num 9239)) :
    Γ ⊢[PRAAx] rem (positive H z * negative M H z) M ≐ rem (num 2310) M := by
  refine rem_eq_of_eq (k₁ := H*H*quo (z*z+num 9239) M)
    (k₂ := H*H*(z+z*z)+num 2310*(M+two)) u ?_
  unfold positive negative
  ipra_lc - 𝔞 H * 𝔞 H * natEq (eq_of_dvd' u r) -
    𝔞 H * 𝔞 H * 𝔞 (z+z*z) * natEq u + 2310 * 𝔞 (two*H+(M+one)) * natEq h

#print axioms conjugate_sum
#print axioms conjugate_difference
#print axioms conjugate_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
