import IPRADerivations.Algebra.FiniteSeries.RationalWordSlice
import IPRADerivations.Algebra.FiniteSeries.RationalWordAverage

/-! # Weighted and averaged rational word slices

Combine the prefactors once for the whole slice. The summation
program may receive a different argument at each word. -/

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

open RationalDeterminantPrimeIntegral (integralTerms)
open RationalNaturalFractions (inverseNat)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open RationalConvolutionLinear (integralFamily weightedTable weighted_table_integral
  integral_scale_weights scaleWeights integral_inverse_square_power integral_average)

theorem integral_slice_average (max : Maximal Consistent Ω) (p h k y : PTm n)
    (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hh : le one h ∈ Ω) (unit : neg (dvd p h) ∈ Ω)
    (sample : ∃ (g : PTm 2) (T u : PTm n),
      (y ≐ unitWeight (RationalFiniteSum.sum g T u) (pw (h*h) k)) ∈ Ω ∧
      integralTerms g p u T ∈ Ω) :
    integral p y ∈ Ω := by
  obtain ⟨g,T,u,value,terms⟩ := sample
  have nil : Uses Ω [] := by simp [Uses]
  have ctx := prepend value (prepend terms (prepend hh (prepend unit nil)))
  exact close max ctx (integral_congr _ (item ctx 0)
    (integral_average g _ _ _ _ _ hp.wk.wk.wk.wk (item ctx 2) (item ctx 3) (item ctx 1)))

theorem live_slice_of_weighted (max : Maximal Consistent Ω) (p d L B r s c : PTm n) (y : PTm n → PTm n)
    (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p) :
    let valid := fun e => word d L e d ∈ Ω
    ((∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm n),
        (d ≐ s*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (wordBlock d L) ∈ Ω ∧
        ∀ e, valid e →
          ∃ u : PTm n,
            (y e ≐ RationalFiniteSum.sum g T u) ∈ Ω ∧
            wordPowerTerms f g d L W A T B r e d (pw c j) u ∈ Ω) →
    liveWordSlice Ω p d L B r s c y := by
  intro valid grid live
  have nil : Uses Ω [] := by simp [Uses]
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid live
  have rows := prepend hw (prepend ha nil)
  refine ⟨weightedTable f W A T (wordBlock d L),j,deg,?_,?_⟩
  · exact close max rows (weighted_table_integral f _ _ _ _ _ hp.wk.wk (item rows 0) (item rows 1))
  intro e w
  obtain ⟨u,value,terms⟩ := read e w
  have ctx := prepend w (prepend value (prepend terms nil))
  exact close max ctx ((item ctx 1).eqTrans
    (weighted_word_sum f g d L W A T _ _ e d _ _ (item ctx 0) (le_refl d) (item ctx 2)))

theorem live_slice_of_average (max : Maximal Consistent Ω) (p d L B r s c h k : PTm n) (y : PTm n → PTm n)
    (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hh : le one h ∈ Ω) (unit : neg (dvd p h) ∈ Ω) :
    let valid := fun e => word d L e d ∈ Ω
    let N := pw (h*h) k
    ((∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm n),
        (d ≐ s*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (wordBlock d L) ∈ Ω ∧
        ∀ e, valid e →
          ∃ u : PTm n,
            (y e ≐ unitWeight (RationalFiniteSum.sum g T u) N) ∈ Ω ∧
            wordPowerTerms f g d L W A T B r e d (pw c j) u ∈ Ω) →
    liveWordSlice Ω p d L B r s c y := by
  intro valid N grid live
  have nil : Uses Ω [] := by simp [Uses]
  have base := prepend hh (prepend unit nil)
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid live
  let W' := scaleWeights (inverseNat N) W T
  refine ⟨weightedTable f W' A T (wordBlock d L),j,deg,?_,?_⟩
  · have ctx := prepend hw (prepend ha base)
    exact close max ctx (weighted_table_integral f _ _ _ _ _ hp.wk.wk.wk.wk
      (integral_scale_weights _ _ _ _ hp.wk.wk.wk.wk
        (integral_inverse_square_power _ _ _ hp.wk.wk.wk.wk (item ctx 2) (item ctx 3)) (item ctx 0))
      (item ctx 1))
  intro e w
  obtain ⟨u,value,terms⟩ := read e w
  have ctx := prepend w (prepend value (prepend terms nil))
  exact close max ctx ((item ctx 1).eqTrans
    (averaged_word_sum f g d L W A T _ _ e d _ u N (item ctx 0) (le_refl d) (item ctx 2)))

#print axioms integral_slice_average
#print axioms live_slice_of_weighted
#print axioms live_slice_of_average

end LeanProofs.IPRA.Algebra.FiniteSeries
