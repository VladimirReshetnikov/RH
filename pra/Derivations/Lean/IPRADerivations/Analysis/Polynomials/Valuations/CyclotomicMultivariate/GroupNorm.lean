import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupUniform

/-!
# Nonvanishing and determinant bounds for group-ring twists

For coefficients commuting with I−U, the local value of the
twisted sum is the normalized valuation of its determinant. Both
determinants in the resulting inequality are nonzero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open CyclotomicPowers (argument_commutes)
open PrimePowerGauss (denom)
open RationalCyclicAction (difference subst_difference subst_commutes commute_add commute_id flip)
open RationalCyclotomicLattice (action localValue subst_localValue)
open RationalLocalExceptional (natVal)
open RationalMatrixHorner (central subst_central central_at)
open RationalMatrixHorner.Multivariate (centralPolynomial integralPolynomial integralPoint
  increment subst_increment increment_at)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H P X D s d N K M r L C B R k j : PTm n}

private theorem central_increment {W : PTm n} (a : Γ ⊢[PRAAx] central m s X W) :
    Γ ⊢[PRAAx] central m s (increment m X s s) W := by
  unfold central
  ipra_enter [hi] with [a] using [subst_central,subst_commutes,subst_entry,subst_increment]
  ipra_rw [increment_at _ _ hi] using [subst_commutes]
  exact flip (commute_add (commute_id _ _) (flip (central_at a hi)))

theorem source_norm (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] valid p U m H P X s d N r L)
    (c : Γ ⊢[PRAAx] centralPolynomial m P d (difference U m))
    (fin : Γ ⊢[PRAAx] valIsFin (sourceCost p U m H P X s d)) :
    Γ ⊢[PRAAx] measured p U m H P (increment m X s s) s d := by
  have q := a.andE₂.andE₂
  refine norm_of_finite hp u dim a.andE₂.andE₁ c (integral_increment hp (integral_initial q))
    (central_increment ?_) fin
  unfold central
  ipra_enter [hi] with [q] using [subst_initial,subst_commutes,subst_entry,subst_difference]
  exact (initial_at q hi).andE₂.andE₁

def groupNorm (p U m H P s d R j : PTm n) := determinant (groupValue p U m H P s d R j) m
ipra_subst groupNorm [subst_determinant,subst_groupValue]

theorem group_norm (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] integralPolynomial p m P d)
    (c : Γ ⊢[PRAAx] centralPolynomial m P d (difference U m))
    (fin : Γ ⊢[PRAAx] valIsFin (groupCost p U m H P s d R j)) :
    let q := groupNorm p U m H P s d R j
    Γ ⊢[PRAAx] nonzero q ⋏ valEq (groupCost p U m H P s d R j) (valFin (natVal p q) m) := by
  have x := integral_increment hp (integral_substitution s R j hp u)
  have e : Γ ⊢[PRAAx] groupCost p U m H P s d R j ≐
      sourceCost p U m H P (substitution p U m H s R j) s d := by
    unfold groupCost sourceCost cost
    ipra_rw [groupValue_eq] using [subst_localValue]
  have q := groupValue_eq (Γ := Γ) p U m H P s d R j
  dsimp only [groupNorm]
  ipra_rw [e,q] using [subst_nonzero,subst_valEq,subst_determinant,subst_valFin,
    RationalLocalExceptional.subst_natVal]
  ipra_rw [e] at fin using [subst_valIsFin]
  refine norm_of_finite hp u dim a c x (central_increment ?_) fin
  unfold central
  ipra_enter [hi] using [subst_commutes,subst_entry,subst_substitution,subst_difference]
  ipra_rw [substitution_at _ _ _ _ _ _ hi] using [subst_commutes]
  exact argument_commutes _ _ _ _ _ _ _

theorem group_norm_at (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (sourceSum p U m H D s d K) (valFin B one))
    (e : Γ ⊢[PRAAx] responses p U m H D s d K M R C)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference U m)) :
    let P := polynomial D k
    let X := increment m (original D k) s s
    let q := groupNorm p U m H P s d R j
    Γ ⊢[PRAAx] nonzero (norm m P X s d) ⋏ nonzero q ⋏
      valLE (valFin (natVal p q) m) (valAdd (normCost p m P X s d) (valFin one C)) := by
  have y := responses_at e hk hj b
  have f := valIsFin_of_valLE_fin (valLE_trans (source_le p U m H D s d hk) cap) (valFin_isFin _ _)
  have x := source_norm hp u dim (rows_at a hk) c f
  have z := group_norm hp u dim (rows_at a hk).andE₂.andE₁ c
    (valIsFin_of_valLE_fin y (valAdd_isFin f (valFin_isFin _ _)))
  exact .andI x.andE₁ (.andI z.andE₁ (valLE_trans z.andE₂.andE₂
    (valLE_trans y (valAdd_mono x.andE₂.andE₁ (valLE_refl _)))))

#print axioms source_norm
#print axioms group_norm
#print axioms group_norm_at

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
