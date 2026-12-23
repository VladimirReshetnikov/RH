import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ResidueEigenvalue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Recovering root powers from a Ramanujan column relation

Suppose a combination of the first k columns reproduces column j
modulo a prime power. Testing the columns at a separated Dth root
and cancelling D gives the same relation between the powers of that root.
The prime must be coprime to D and can occur to arbitrary precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open ModularArithmetic (prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q F R S W D j k x p h : PTm n} {r : PTm 2}

def reproduces (r : PTm 2) (q D j k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    rem (inst2 (columnSum residueColumn r) (var 0)
      (Syn.shift (pairT k (pairT (pairT q D) x)))) (Syn.shift q) ≐
    rem (inst2 residueColumn (var 0) (Syn.shift (pairT j (pairT q D)))) (Syn.shift q))

ipra_subst reproduces [Syn.shift,Syn.subst_subst,subst_inst2,subst_pairT,rem,subst_ap2]

variable [Coefficients] [ModularCoefficients]

theorem scaled_power_relation (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D)
    (hk : Γ ⊢[PRAAx] le k D) (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D)
    (rel : Γ ⊢[PRAAx] reproduces r q D j k x) :
    Γ ⊢[PRAAx] coeffScale q F D (scalarPowerSum r q F R S W k x) ≐
      coeffScale q F D (coeffPower q F R S W j) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (residue_eigenvalue hq hF hR hD hj sep)
  refine Prf.eqTrans ?_ (scalar_power_sum_congr F R S W pos rel)
  refine (column_power_sum r x pos ?_).eqSymm
  ipra_enter [hi] with [hq,hF,hR,hD,hk,sep] using
    [subst_pairT,subst_separatedPowers,pw]
  exact residue_eigenvalue hq hF hR hD (lt_of_lt_of_le hi hk) sep

theorem power_relation (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] le one h) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D)
    (hk : Γ ⊢[PRAAx] le k D) (sep : Γ ⊢[PRAAx] separatedPowers (pw p h) F R S W D)
    (rel : Γ ⊢[PRAAx] reproduces r (pw p h) D j k x) :
    Γ ⊢[PRAAx] scalarPowerSum r (pw p h) F R S W k x ≐ coeffPower (pw p h) F R S W j := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have pos := le_trans Common.one_le_two hq
  exact cancel_unit_scale pos (prime_power_inverse p h D hp hh nd)
    (scalar_power_normal _ _ _ _ _ _ _ pos) (power_normal S W j hq hF hR)
    (scaled_power_relation hq hF hR hD hj hk sep rel)

#print axioms scaled_power_relation
#print axioms power_relation

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
