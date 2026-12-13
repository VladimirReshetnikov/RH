import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCube

/-! Natural lifts of isotropic columns for the trace block [[2,1],[1,4620]].
The second coordinate pred M represents −1. -/
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

variable {M H z : PTm n}

def normColumn (x y : PTm n) := x*(two*x+one*y)+y*(one*x+num 4620*y)

ipra_subst normColumn

theorem column_zero (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (s : Γ ⊢[PRAAx] rem (x+y) M ≐ rem one M)
    (h : Γ ⊢[PRAAx] rem (x*y) M ≐ rem (num 2310) M) :
    Γ ⊢[PRAAx] dvd M (normColumn x (pred M)) := by
  refine Prf.eqTrans (rem_eq_of_eq (y := zero)
    (k₁ := two*x*quo one M + two*quo (x*y) M + num 4620)
    (k₂ := two*x*quo (x+y) M + two*quo (num 2310) M + two*x + num 4620*pred M)
    u ?_) (rem_zero M)
  unfold normColumn
  ipra_lc 𝔞 two * 𝔞 x * natEq (eq_add_quo_of_rem_eq u s)
    - 𝔞 two * natEq (eq_add_quo_of_rem_eq u h)
    - (𝔞 (two*x) + 4620 * (𝔞 (pred M) - 1)) * natEq u

theorem cube_isotropic (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let M := cube p
    Γ ⊢[PRAAx] dvd M (normColumn (alphaCube p q) (pred M)) ⋏
      dvd M (normColumn (betaCube p q) (pred M)) := by
  have h := cube_roots hp hq a
  have u := cube_pos hp
  exact .andI (column_zero u h.andE₁ h.andE₂.andE₁)
    (column_zero u ((congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans h.andE₁)
      ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans h.andE₂.andE₁))

def invRoot (p q : PTm n) := two*multCube p q*rootCube p q

ipra_subst invRoot [subst_multCube, subst_rootCube]

theorem inverse_root (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] rem (rootCube p q * invRoot p q) (cube p) ≐ rem one (cube p) := by
  have h := eq_of_dvd' (cube_pos hp) (cube_root hp hq a)
  refine rem_eq_of_eq (k₁ := one)
    (k₂ := two*multCube p q*quo (rootCube p q*rootCube p q+num 9239) (cube p)) (cube_pos hp) ?_
  unfold invRoot
  ipra_lc 𝔞 two * 𝔞 (multCube p q) * natEq h + natEq (cube_factor hq a)

#print axioms cube_isotropic
#print axioms inverse_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
