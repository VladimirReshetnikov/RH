import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Array

/-!
# Selecting one column for several exponents

The row bound charges each polynomial according to its original
Gauss index. Increasing the precision parameter from C to p^M C
accounts for retaining only p^(h−M) columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open CyclotomicAverage (degree subst_degree degree_succ charge subst_charge aggregate_charge
  targets subst_targets target_at)
open PrimePowerGauss (denom)
open RationalCyclotomicLattice (action subst_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T J : PTm 2} {p U m H h N z K M r L C D k : PTm n}

private theorem append (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le (M+L) h) (hi : Γ ⊢[PRAAx] le h H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (hk : Γ ⊢[PRAAx] lt k K)
    (ih : Γ ⊢[PRAAx] valLE (rows X T J p U m H h N z k M)
      (valAdd (valNatMul (width p h M) (valSum T k z))
        (valNatMul (degree X p U m H h N z k) (charge p h)))) :
    Γ ⊢[PRAAx] valLE (rows X T J p U m H h N z (succ k) M)
      (valAdd (valNatMul (width p h M) (valSum T (succ k) z))
        (valNatMul (degree X p U m H h N z (succ k)) (charge p h))) := by
  have a := target_at t hk
  have j := powers_at u hk
  have f := valIsFin_of_valLE_fin (valSum_le_of_mem T z hk) fin
  have b := valLE_trans (row_at X T J p U m H h N z k M).andE₁
    (row_bound hp s hN a.andE₁ j.andE₁ j.andE₂ hr hL lo hi f a.andE₂)
  unfold rows
  ipra_rw [valSum_succ,valSum_succ,degree_succ] using [subst_valLE,subst_valAdd,subst_valNatMul]
  exact valLE_trans (SymmetricLoss.pair ih b)
    (valAdd_mono (valNatMul_distrib_add _ _ _).andE₂ (valNatMul_add _ _ _).andE₂)

theorem rows_bound (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le (M+L) h) (hi : Γ ⊢[PRAAx] le h H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z)) :
    Γ ⊢[PRAAx] valLE (rows X T J p U m H h N z K M)
      (valAdd (valNatMul (width p h M) (valSum T K z))
        (valNatMul (degree X p U m H h N z K) (charge p h))) := by
  ipra_induct_upto K (valLE_QF _ _) using [subst_valLE,subst_rows,subst_valAdd,subst_valNatMul,
    subst_width,subst_valSum,subst_degree,subst_charge]
  · exact valLE_trans (valEq_of_eq (valSum_zero _ _)).andE₁ (valLE_zero_left _)
  · ipra_step [ih,hk] with [hp,s,hN,hr,hL,lo,hi,t,u,fin] using [subst_prime,subst_action,
      subst_targets,subst_powers,subst_valIsFin,subst_valLE,subst_rows,subst_valAdd,subst_valNatMul,
      subst_width,subst_valSum,subst_degree,subst_charge]
    exact append hp s hN hr hL lo hi t u fin hk ih

theorem prefix_charge (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (hm : Γ ⊢[PRAAx] le M h)
    (small : Γ ⊢[PRAAx] lt (p*(pw p M*C)*(h+two)*D) (denom p h)) :
    Γ ⊢[PRAAx] valLE (valNatMul D (charge p h)) (valNatMul (width p h M) (valFin one C)) := by
  have c := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp) M) hC
  refine valLE_trans (aggregate_charge hp c small)
    (valLE_trans (valNatMul_valFin _ _ c).andE₁ (valLE_trans
      (valLE_valFin _ _ _ _ c hC ?_) (valNatMul_valFin _ _ hC).andE₂))
  have e := (congrAp2 powF (eq_add_of_le hm) (.eqRefl p)).eqTrans (pw_add _ _ _)
  unfold width
  ipra_le sl (le_refl zero) with -𝔞 C*natEq e

theorem common_column (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le (M+L) h) (hi : Γ ⊢[PRAAx] le h H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (hC : Γ ⊢[PRAAx] le one C)
    (small : Γ ⊢[PRAAx] lt (p*(pw p M*C)*(h+two)*degree X p U m H h N z K) (denom p h)) :
    let i := select X T J p U m H h N z K M
    Γ ⊢[PRAAx] lt i (width p h M) ⋏
      valLE (cost X T J p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) :=
  ClippedFamily.select_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    (valLE_trans (rows_bound hp s hN hr hL lo hi t u fin)
      (valLE_trans (valAdd_mono (valLE_refl _)
        (prefix_charge hp.andE₁ hC (le_trans (le_add_right _ _) lo) small))
        (valNatMul_distrib_add _ _ _).andE₂))

#print axioms rows_bound
#print axioms prefix_charge
#print axioms common_column

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
