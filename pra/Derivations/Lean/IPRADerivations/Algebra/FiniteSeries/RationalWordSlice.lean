import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.Algebra.FiniteSeries.RationalWordOrder
import IPRADerivations.Foundations.MaximalContexts.Closure

/-! # Rational word products on a homogeneous slice

An integral constant suffices at degree zero. At positive degree
only slices with a nonzero value require a prefactor. All words
share the same prefactor and dilation exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MaximalContexts
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)

theorem integral_constant_slice (max : Maximal Consistent Ω) (G : PTm 2) (p q d L x : PTm n)
    (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (constant : (d ≐ zero) ∈ Ω → integral p (inst2 G zero x) ∈ Ω)
    (hd : le one d ∉ Ω) (e : PTm n) (w : word d L e d ∈ Ω) :
    integral p (multiply (natCode q) (inst2 G e x)) ∈ Ω := by
  have nil : Uses Ω [] := by simp [Uses]
  have hz : (d ≐ zero) ∈ Ω := by
    rcases LeanProofs.IPRA.Foundations.MaximalContexts.split max (close max nil (zero_or_succ d)) with z | s
    · exact z
    exact (hd (close max (prepend s nil) (Common.one_le_of_pos Prf.hyp0))).elim
  have ctx := prepend w (prepend hz (prepend (constant hz) nil))
  exact close max ctx (integral_word_constant G p q d L e d x hp.wk.wk.wk
    (item ctx 0) (item ctx 1) (item ctx 2))

/-- The degree step and the base of the denominator are independent. -/
def liveWordSlice (Ω : Set (Fm PTm n)) (p d L B r s c : PTm n) (y : PTm n → PTm n) : Prop :=
  (∃ e, word d L e d ∈ Ω ∧ (y e ≐ scalarZero) ∉ Ω) →
    ∃ A j : PTm n, (d ≐ s*j) ∈ Ω ∧ coefficients p A (wordBlock d L) ∈ Ω ∧
      ∀ e, word d L e d ∈ Ω →
        let u := wordPowerRead d L (rationalWordTable d L A) B r e d
        (y e ≐ unitWeight u (pw c j)) ∈ Ω

theorem word_slice_of_live (max : Maximal Consistent Ω) (p d L B r r' s c : PTm n) (y : PTm n → PTm n)
    (hr : ([] : List (Fm PTm n)) ⊢[PRAAx] r' ≐ r)
    (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (grid : liveWordSlice Ω p d L B r s c y) :
    ∃ A j : PTm n, coefficients p A (wordBlock d L) ∈ Ω ∧
      ∀ e, word d L e d ∈ Ω →
        let u := wordPowerRead d L (rationalWordTable d L A) B r' e d
        ((d ≐ s*j ⋏ y e ≐ unitWeight u (pw c j)) ⋎
          (u ≐ scalarZero ⋏ y e ≐ scalarZero)) ∈ Ω := by
  have nil : Uses Ω [] := by simp [Uses]
  by_cases live : ∃ e, word d L e d ∈ Ω ∧ (y e ≐ scalarZero) ∉ Ω
  · obtain ⟨A,j,deg,ha,read⟩ := grid live
    refine ⟨A,j,ha,?_⟩
    intro e w
    have ctx := prepend deg (prepend (read e w) nil)
    refine close max ctx (.orI₁ (.andI (item ctx 0) ?_))
    ipra_rw [hr.wk.wk] using [subst_wordPowerRead,RationalNaturalFractions.subst_unitWeight]
    exact item ctx 1
  refine ⟨_,zero,close max nil (zero_weights_integral p _ hp),?_⟩
  intro e w
  have van : (y e ≐ scalarZero) ∈ Ω := by
    by_contra ne
    exact live ⟨e,w,ne⟩
  have ctx := prepend w (prepend van nil)
  exact close max ctx (.orI₂ (.andI
    (zero_word_power_read _ _ _ _ _ _ (item ctx 0) (le_refl d)) (item ctx 1)))

#print axioms integral_constant_slice
#print axioms word_slice_of_live

end LeanProofs.IPRA.Algebra.FiniteSeries
