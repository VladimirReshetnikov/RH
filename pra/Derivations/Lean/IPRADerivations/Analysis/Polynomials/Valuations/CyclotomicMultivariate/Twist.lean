import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.CharacterExtraction
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.CharacterLaws
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Uniform

/-!
# Products of the selected roots with prescribed exponents

Given exponents E, compute ∏ᵢ Zᵢ^Eᵢ. Addition of the exponents
modulo pᴺ becomes multiplication of matrices as soon as N is at
least the uniform bound. A multiple of E isolating coordinate i
recovers the actual root Zᵢ as a power of the product.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalCyclicAction
open RationalCyclotomicLattice (action subst_action stride_eq)
open RationalMatrixAlgebra
open RationalMatrixHorner.Multivariate (integralPoint monomial_integral character subst_character
  character_period character_add sumMod unitVectorMod extract)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H s s₀ N M r L C B R i k a E F G : PTm n}

private def rootBody : PTm 2 :=
  let x := fstT (var (n := 2) 1)
  let y := sndT (var (n := 2) 1)
  rootAt (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (fstT y) (sndT y) (var 0)

def rootList (p U m H s R : PTm n) :=
  sequence rootBody s (pairT (pairT (pairT p U) (pairT m H)) (pairT R s))
ipra_subst rootList [subst_sequence]

def twist (p U m H s R E : PTm n) := character m (rootList p U m H s R) E s
ipra_subst twist [subst_character,subst_rootList]

theorem rootList_at (p U m H R : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (rootList p U m H s R) i ≐ rootAt p U m H R s i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [rootBody,subst_rootAt]

theorem commuting_roots (p U m H s R : PTm n) :
    Γ ⊢[PRAAx] commuting (rootList p U m H s R) m s := by
  have e : Γ ⊢[PRAAx] commutes U U m := matEq_refl _ _ _
  unfold commuting centralizes
  ipra_enter [hi,hk] with [e] using [subst_commutes,subst_entry,subst_rootList]
  ipra_rw [rootList_at _ _ _ _ _ hi,rootList_at _ _ _ _ _ (lt_of_lt_of_le hk (le_of_lt hi))]
    using [subst_commutes]
  exact commute_power _ (commute_power _ (flip (commute_power _ (commute_power _ e))))

theorem integral_roots (s R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H) :
    Γ ⊢[PRAAx] integralPoint p m (rootList p U m H s R) s := by
  unfold integralPoint
  ipra_enter [hi] with [hp,u] using [subst_prime,subst_action,subst_integralRect,
    subst_entry,subst_rootList]
  ipra_rw [rootList_at _ _ _ _ _ hi] using [subst_integralRect]
  exact power_integral _ _ _ _ hp (power_integral _ _ _ _ hp u.andE₁)

theorem twist_integral (s R E : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H) :
    Γ ⊢[PRAAx] integralRect p (twist p U m H s R E) m m :=
  monomial_integral E s hp (integralRect_identityMat _ _ hp) (integral_roots s R hp u)

theorem periodic_roots (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R) :
    Γ ⊢[PRAAx] periodic (rootList p U m H s R) m (pw p N) s := by
  unfold periodic
  ipra_enter [hi] with [large,z] using [subst_orderBound,subst_uniformRoots,subst_matEq,subst_power,
    subst_identityMat,subst_entry,subst_rootList,pw,subst_ap2]
  ipra_scope i sh _
  have e := stride_eq (sh p) large
  ipra_rw [rootList_at _ _ _ _ _ hi,e.eqTrans (mul_comm _ _)] using [subst_matEq,subst_power]
  exact period_multiple _ (uniformRoots_at z hi).andE₁

theorem twist_period (E : PTm n) (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R) :
    Γ ⊢[PRAAx] matEq (power (twist p U m H s R E) m (pw p N)) (identityMat m) m m :=
  character_period E (commuting_roots _ _ _ _ _ _) (periodic_roots large z)

theorem twist_add (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (e : Γ ⊢[PRAAx] sumMod E F G (pw p N) s) :
    Γ ⊢[PRAAx] matEq (twist p U m H s R G)
      (matMul (twist p U m H s R E) (twist p U m H s R F) m m m) m m :=
  character_add (commuting_roots _ _ _ _ _ _) (periodic_roots large z)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) e

theorem twist_extract (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (e : Γ ⊢[PRAAx] unitVectorMod E s (pw p N) a i) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] matEq (rootAt p U m H R s i) (power (twist p U m H s R E) m a) m m :=
  matEq_symm (matEq_trans (extract (commuting_roots _ _ _ _ _ _) (periodic_roots large z)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) e hi) (matEq_of_eq (rootList_at _ _ _ _ _ hi)))

#print axioms rootList_at
#print axioms commuting_roots
#print axioms integral_roots
#print axioms twist_integral
#print axioms periodic_roots
#print axioms twist_period
#print axioms twist_add
#print axioms twist_extract

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
