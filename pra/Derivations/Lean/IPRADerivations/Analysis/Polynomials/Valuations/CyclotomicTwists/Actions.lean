import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicTwists.Selection

/-!
# Action and generator estimates for the selected twists

A table of exponent vectors that adds modulo pᴺ gives
multiplicative values for every power of the twist. The zero
vector acts trivially. Any row that generates a coordinate acts
nontrivially at powers 1 through M. For at most s₀ such generator
rows the sum of distances has valuation cost at most 1/(2C).
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open CyclotomicMultivariate (twist twist_period twist_add twist_far twist_sum images distanceSum
  rootList rootList_at subst_rootList commuting_roots periodic_roots witnesses)
open CyclotomicPowers (argument)
open PrimePowerGauss (denom)
open RationalCyclicAction (power subst_power power_product power_period power_of_matEq
  commutes subst_commutes commute_power commute_id flip)
open RationalCyclotomicLattice (action localValue)
open RationalMatrixAlgebra
open RationalMatrixHorner (central)
open RationalMatrixHorner.Multivariate (monomial_commutes sumMod unitVectorMod prefix_trivial)
open RationalMatrixValuation (power_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s s₀ d N K M C B R E F G j W i a : PTm n}

theorem twist_commutes (p H s R E : PTm n) (c : Γ ⊢[PRAAx] commutes W U m) :
    Γ ⊢[PRAAx] commutes (twist p U m H s R E) W m := by
  have h : Γ ⊢[PRAAx] central m s (rootList p U m H s R) W := by
    unfold central
    ipra_enter [hi] with [c] using [subst_commutes,subst_entry,subst_rootList]
    ipra_rw [rootList_at _ _ _ _ _ hi] using [subst_commutes]
    exact flip (commute_power _ (commute_power _ c))
  exact monomial_commutes E (flip (commute_id _ _)) h (le_refl _)

theorem commute_twists (p U m H s R E F : PTm n) :
    Γ ⊢[PRAAx] commutes (twist p U m H s R E) (twist p U m H s R F) m :=
  twist_commutes p H s R E (twist_commutes p H s R F (matEq_refl _ _ _))

theorem periodic (E j : PTm n) (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R) :
    Γ ⊢[PRAAx] matEq (power (power (twist p U m H s R E) m j) m (pw p N)) (identityMat m) m m :=
  power_period _ (twist_period _ large z.andE₁)

theorem multiplicative (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (e : Γ ⊢[PRAAx] sumMod E F G (pw p N) s) :
    Γ ⊢[PRAAx] matEq (power (twist p U m H s R G) m j)
      (matMul (power (twist p U m H s R E) m j) (power (twist p U m H s R F) m j) m m m) m m :=
  power_product _ (twist_add hp large z.andE₁ e) (commute_twists _ _ _ _ _ _ _ _)

theorem trivial (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (e : Γ ⊢[PRAAx] unitVectorMod E s (pw p N) one s) :
    Γ ⊢[PRAAx] matEq (power (twist p U m H s R E) m j) (identityMat m) m m := by
  have q := prefix_trivial (commuting_roots _ _ _ _ _ _) (periodic_roots large z.andE₁)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) e (le_refl _) (le_refl _)
  have h := power_period j q
  exact matEq_trans (matEq_symm (power_one _ _)) h

theorem nontrivial (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hs₀ : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (e : Γ ⊢[PRAAx] unitVectorMod E s (pw p N) a i) (hi : Γ ⊢[PRAAx] lt i s) :
    let A := twist p U m H s R E
    Γ ⊢[PRAAx] neg (matEq (power A m j) (identityMat m) m m) ⋏
      valLE (localValue p U m H (argument A m j)) (valFin one (denominator s₀ C)) :=
  twist_far hp u dim (denominator_pos hs₀ hC) (denominator_pos hs₀ hC) large z.andE₁ hj b e hi

theorem generator_bound (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hs₀ : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (g : Γ ⊢[PRAAx] witnesses s (pw p N) G W) (hW : Γ ⊢[PRAAx] le W s₀) :
    Γ ⊢[PRAAx] valLE (distanceSum p U m H (images p U m H s R G W) W j) (half C) :=
  valLE_trans (twist_sum hp u dim (denominator_pos hs₀ hC) (denominator_pos hs₀ hC)
    large z.andE₁ hj b g hW) (radius_sum hs₀ hC).andE₁

#print axioms twist_commutes
#print axioms commute_twists
#print axioms periodic
#print axioms multiplicative
#print axioms trivial
#print axioms nontrivial
#print axioms generator_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists
