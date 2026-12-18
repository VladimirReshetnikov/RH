import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Expansion

/-!
# Simultaneous evaluation at every power from 1 through M

The rows expanded for distinct exponents share one root tuple R.
The inflation in each individual evaluation is bounded by 1/C.
It costs an extra factor M in the initial sum budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrimePowerGauss (denom)
open RationalCyclotomicLattice (action)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N K M r L C B R P X k j : PTm n}

def powers (p U m H P X s d M R C : PTm n) :=
  Fm.all (le one (var 0) ⟶ le (var 0) (Syn.shift M) ⟶
    estimate (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (Syn.shift P) (Syn.shift X) (Syn.shift s) (Syn.shift d)
      (Syn.shift R) (var 0) (Syn.shift C))
ipra_subst powers [subst_estimate,Syn.subst_shift,Syn.shift_subst]

def allPowers (p U m H D s d K M R C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    powers (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (polynomial (Syn.shift D) (var 0)) (original (Syn.shift D) (var 0))
      (Syn.shift s) (Syn.shift d) (Syn.shift M) (Syn.shift R) (Syn.shift C))
ipra_subst allPowers [subst_powers,subst_polynomial,subst_original,Syn.subst_shift,Syn.shift_subst]

theorem allPowers_at (a : Γ ⊢[PRAAx] allPowers p U m H D s d K M R C)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (hm : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] estimate p U m H (polynomial D k) (original D k) s d R j C := by
  ipra_specialize a at k as e with [hk] using [allPowers,subst_powers,subst_polynomial,subst_original]
  ipra_elim e at j with [hj,hm] using [powers,subst_estimate]

private theorem at_power (a : Γ ⊢[PRAAx] estimates p U m H (expand D K M) s d (M*K) R C)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (hm : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] estimate p U m H (polynomial D k) (original D k) s d R j C := by
  have h := Common.pos_of_one_le hj
  have hz := lt_of_lt_of_le (Common.pred_lt h) hm
  have e := expand_at D hk hz
  have b := estimates_at a (index_lt hk hz)
  ipra_rw [e.andE₁,e.andE₂.andE₁,e.andE₂.andE₂.eqTrans h.eqSymm] at b using [subst_estimate]
  exact b

theorem allPowers_of_estimates
    (a : Γ ⊢[PRAAx] estimates p U m H (expand D K M) s d (M*K) R C) :
    Γ ⊢[PRAAx] allPowers p U m H D s d K M R C := by
  unfold allPowers powers
  ipra_enter [hk,hj,hm] with [a] using [subst_estimates,subst_expand,subst_estimate,
    subst_polynomial,subst_original]
  exact at_power a hk hj hm

theorem expanded_cap (M : PTm n)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p U m H D s d K) (valFin B one)) :
    Γ ⊢[PRAAx] valLE (initialSum p U m H (expand D K M) s d (M*K)) (valFin (M*B) one) :=
  valLE_trans (expanded_sum _ _ _ _ _ _ _ _ _).andE₁
    (valLE_trans (valNatMul_mono M cap) (valNatMul_valFin M B (le_refl one)).andE₁)

def tuple (p U m H D s d N K M L C B : PTm n) :=
  output p U m H (expand D K M) s d N (M*K) M L C (M*B)
ipra_subst tuple [subst_output,subst_expand]

theorem move_powers (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C (M*B)) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p U m H D s d K) (valFin B one)) :
    let R := tuple p U m H D s d N K M L C B
    Γ ⊢[PRAAx] roots p U m H s M r L C (M*B) R ⋏ allPowers p U m H D s d K M R C := by
  have e := move hp u hN hM hC hr hL large dim (expanded_family hM a) (expanded_cap M cap)
  exact .andI e.andE₁ (allPowers_of_estimates e.andE₂.andE₁)

#print axioms allPowers_at
#print axioms allPowers_of_estimates
#print axioms expanded_cap
#print axioms move_powers

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
