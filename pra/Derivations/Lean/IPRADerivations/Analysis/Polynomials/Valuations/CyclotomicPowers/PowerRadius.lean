import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Norm

/-!
# A radius bound for all powers of a cyclotomic root

The valuation of Zʲ−I is the p-part of j times that of Z−I
as long as Zʲ is nontrivial. A bound r/(LM) on the latter with
r ≤ L guarantees nontriviality for 1 ≤ j ≤ M, and gives the
bound r/L on the former.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (val_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd pw_val_pos cof_not_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open CyclotomicAverage (root)
open PrimePowerGauss (denom denom_pos)
open RationalCyclicAction (subst_power)
open RationalCyclotomicLattice (action localValue subst_localValue valid_of_action restrict
  restrict_action stride unit_gauge node_integral node_localValue)
open RationalLatticeDivisibility (gauge_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H h i j r L M : PTm n}

theorem argument_radius (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] action p U m H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (hj : Γ ⊢[PRAAx] le one j) (lo : Γ ⊢[PRAAx] le (val p j) h) (hi : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] valEq (localValue p U m H (argument (root p U m H h i) m j))
      (valFin one (denom p (down p h j))) := by
  have v := turn_action hp s hj
  have b := le_trans (down_le p h j) hi
  have y := node_integral i hp (restrict_action hp v b)
  have eq := root_power U m i hp.andE₁ lo hi
  exact valEq_trans (gauge_congr (valid_of_action hp s) (argument_integral i j h hp s) y
    (matSub_congr_matEq (matEq_symm eq) (matEq_refl _ _ _))) (valEq_trans
      (valEq_symm (unit_gauge hp s (cof_not_dvd hp.andE₁ (Common.pos_of_one_le hj)) y))
      (node_localValue i hp v dim b))

private theorem exponent_le (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (hL : Γ ⊢[PRAAx] le one L) (hr : Γ ⊢[PRAAx] le r L)
    (a : Γ ⊢[PRAAx] le (one*(L*M)) (r*denom p h)) :
    Γ ⊢[PRAAx] le (val p j) h := by
  have e : Γ ⊢[PRAAx] le M (denom p h) := by
    refine mul_le_cancel_at (Common.pos_of_one_le hL) ?_
    ipra_le sl a + 𝔞 (denom p h)*sl hr
  have f : Γ ⊢[PRAAx] lt (denom p h) (pw p (succ h)) := by
    unfold denom
    ipra_le sl (pw_one_le (le_trans Common.one_le_two hp) h) with
      natEq (pw_succ p h) + 𝔞 (pw p h)*natEq (Common.pos_of_two_le hp)
  have q := val_lt hp hj (lt_of_le_of_lt (le_trans b e) f)
  ipra_le sl q

private theorem down_bound (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (lo : Γ ⊢[PRAAx] le (val p j) h) :
    Γ ⊢[PRAAx] le (denom p h) (M*denom p (down p h j)) := by
  have e := le_trans (dvd_le' (pw_val_pos hp) val_dvd (Common.pos_of_one_le hj)) b
  have q : Γ ⊢[PRAAx] pw p h ≐ pw p (val p j)*pw p (down p h j) :=
    (congrAp2 powF (eq_add_of_le lo) (.eqRefl p)).eqTrans (pw_add _ _ _)
  unfold denom
  ipra_le 𝔞 (pred p*pw p (down p h j))*sl e with -𝔞 (pred p)*natEq q

private theorem at_level (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] action p U m H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (hL : Γ ⊢[PRAAx] le one L) (hr : Γ ⊢[PRAAx] le r L) (hi : Γ ⊢[PRAAx] le h H)
    (a : Γ ⊢[PRAAx] valLE (localValue p U m H (matSub (root p U m H h i) (identityMat m) m m))
      (valFin r (L*M))) :
    Γ ⊢[PRAAx] valLE (localValue p U m H (argument (root p U m H h i) m j)) (valFin r L) := by
  have hM := le_trans hj b
  have c := valLE_valFin_elim (denom_pos h hp.andE₁) (Common.one_le_mul _ _ hL hM)
    (valLE_trans (node_localValue i hp s dim hi).andE₂ a)
  have lo := exponent_le hp.andE₁ hj b hL hr c
  refine valLE_trans (argument_radius i hp s dim hj lo hi).andE₁
    (valLE_valFin _ _ _ _ (denom_pos _ hp.andE₁) hL ?_)
  refine mul_le_cancel_at (Common.pos_of_one_le hM) ?_
  ipra_le sl c + 𝔞 r * sl (down_bound hp.andE₁ hj b lo)

theorem power_radius (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] action p U m H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (hL : Γ ⊢[PRAAx] le one L) (hr : Γ ⊢[PRAAx] le r L)
    (a : Γ ⊢[PRAAx] valLE (localValue p U m H (matSub (root p U m H h i) (identityMat m) m m))
      (valFin r (L*M))) :
    Γ ⊢[PRAAx] valLE (localValue p U m H (argument (root p U m H h i) m j)) (valFin r L) := by
  ipra_cases lt_or_le H h as [high,ok] with [hp,s,dim,hj,b,hL,hr,a]
  · have e := (le_of_lt high).eqTrans (le_refl H).eqSymm
    have q := congrAp2 powF e (Prf.eqRefl p)
    unfold root restrict at a ⊢
    ipra_rw [q] at a using [subst_valLE,subst_localValue,subst_matSub,subst_power]
    ipra_rw [q] using [subst_valLE,subst_localValue,subst_argument,subst_power]
    exact at_level hp s dim hj b hL hr (le_refl _) a
  · exact at_level hp s dim hj b hL hr ok a

#print axioms argument_radius
#print axioms power_radius

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
