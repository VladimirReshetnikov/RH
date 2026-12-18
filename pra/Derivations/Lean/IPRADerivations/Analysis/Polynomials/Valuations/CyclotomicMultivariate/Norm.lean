import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Commutation
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Uniform
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.PowerRadius

/-!
# Determinants at the original and specialized points

For coefficients in the centralizer of the cyclotomic action,
finite valuation certifies a nonzero norm. This applies both to
the original evaluations and to every specialization at Zᵢʲ−I.
The same argument makes the distance estimate for each root
power a nonvanishing statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open CyclotomicPowers (argument argument_integral argument_commutes power_radius)
open PrimePowerGauss (denom)
open RationalCyclicAction (difference subst_difference subst_commutes)
open RationalCyclotomicLattice (action subst_action localValue localValue_determinant)
open RationalLocalExceptional (natVal subst_natVal)
open RationalMatrixAlgebra
open RationalMatrixHorner (central)
open RationalMatrixHorner.Multivariate (value subst_value centralPolynomial integralPolynomial
  integralPoint value_commutes value_integral)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H P X D s s₀ d N K M r L C B R k i j : PTm n}

def norm (m P X s d : PTm n) := determinant (value m P X s d) m
ipra_subst norm [subst_determinant,subst_value]

def normCost (p m P X s d : PTm n) := valFin (natVal p (norm m P X s d)) m
ipra_subst normCost [subst_valFin,subst_natVal,subst_norm]

def measured (p U m H P X s d : PTm n) :=
  nonzero (norm m P X s d) ⋏ valEq (cost p U m H P X s d) (normCost p m P X s d)
ipra_subst measured [subst_nonzero,subst_norm,subst_valEq,subst_cost,subst_normCost]

theorem norm_of_finite (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] integralPolynomial p m P d)
    (c : Γ ⊢[PRAAx] centralPolynomial m P d (difference U m))
    (x : Γ ⊢[PRAAx] integralPoint p m X s) (y : Γ ⊢[PRAAx] central m s X (difference U m))
    (fin : Γ ⊢[PRAAx] valIsFin (cost p U m H P X s d)) :
    Γ ⊢[PRAAx] measured p U m H P X s d :=
  localValue_determinant hp u dim (value_commutes c y) (value_integral hp a x) fin

theorem original_le (p U m H D s d : PTm n) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (cost p U m H (polynomial D k) (original D k) s d)
      (initialSum p U m H D s d K) :=
  valLE_trans (valEq_of_eq (old_cost _ _ _ _ _ _ _ _ _ _)).andE₂ (valSum_le_of_mem _ _ hk)

theorem original_norm (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] valid p U m H P X s d N r L)
    (c : Γ ⊢[PRAAx] centralPolynomial m P d (difference U m))
    (fin : Γ ⊢[PRAAx] valIsFin (cost p U m H P X s d)) :
    Γ ⊢[PRAAx] measured p U m H P X s d := by
  have q := a.andE₂.andE₂
  refine norm_of_finite hp u dim a.andE₂.andE₁ c ?_ ?_ fin
  · unfold integralPoint
    ipra_enter [hi] with [q] using [subst_initial,subst_integralRect,subst_entry]
    exact (initial_at q hi).andE₁
  · unfold central
    ipra_enter [hi] with [q] using [subst_initial,subst_commutes,subst_entry,subst_difference]
    exact (initial_at q hi).andE₂.andE₁

theorem substituted_norm (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] integralPolynomial p m P d)
    (c : Γ ⊢[PRAAx] centralPolynomial m P d (difference U m))
    (fin : Γ ⊢[PRAAx] valIsFin (cost p U m H P (substitution p U m H s R j) s d)) :
    Γ ⊢[PRAAx] measured p U m H P (substitution p U m H s R j) s d := by
  refine norm_of_finite hp u dim a c ?_ ?_ fin
  · unfold integralPoint
    ipra_enter [hi] with [hp,u] using [subst_prime,subst_action,subst_integralRect,
      subst_entry,subst_substitution]
    ipra_rw [substitution_at _ _ _ _ _ _ hi] using [subst_integralRect]
    exact argument_integral _ _ _ hp u
  · unfold central
    ipra_enter [hi] using [subst_commutes,subst_difference,subst_entry,subst_substitution]
    ipra_rw [substitution_at _ _ _ _ _ _ hi] using [subst_commutes]
    exact argument_commutes _ _ _ _ _ _ _

theorem norm_at (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p U m H D s d K) (valFin B one))
    (e : Γ ⊢[PRAAx] allPowers p U m H D s d K M R C)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference U m)) :
    let P := polynomial D k
    let X := original D k
    let Y := substitution p U m H s R j
    Γ ⊢[PRAAx] measured p U m H P X s d ⋏ measured p U m H P Y s d ⋏
      valLE (normCost p m P Y s d) (valAdd (normCost p m P X s d) (valFin one C)) := by
  have q := rows_at a hk
  have v := allPowers_at e hk hj b
  have f := valIsFin_of_valLE_fin (valLE_trans (original_le p U m H D s d hk) cap) (valFin_isFin _ _)
  have x := original_norm hp u dim q c f
  have y := substituted_norm hp u dim q.andE₂.andE₁ c
    (valIsFin_of_valLE_fin v (valAdd_isFin f (valFin_isFin _ _)))
  exact .andI x (.andI y (valLE_trans y.andE₂.andE₂
    (valLE_trans v (valAdd_mono x.andE₂.andE₁ (valLE_refl _)))))

theorem power_norm (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hL : Γ ⊢[PRAAx] le one L)
    (hr : Γ ⊢[PRAAx] le r L) (a : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    let A := argument (rootAt p U m H R s i) m j
    let q := determinant A m
    Γ ⊢[PRAAx] nonzero q ⋏ valEq (localValue p U m H A) (valFin (natVal p q) m) ⋏
      valLE (localValue p U m H A) (valFin r L) := by
  have v := power_radius hp u dim hj b hL hr (uniformRoots_at a hi).andE₂
  have z := localValue_determinant hp u dim (argument_commutes _ _ _ _ _ _ _)
    (argument_integral _ _ _ hp u) (valIsFin_of_valLE_fin v (valFin_isFin _ _))
  exact .andI z.andE₁ (.andI z.andE₂ v)

#print axioms norm_of_finite
#print axioms original_le
#print axioms original_norm
#print axioms substituted_norm
#print axioms norm_at
#print axioms power_norm

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
