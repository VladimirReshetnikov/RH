import IPRADerivations.Algebra.FiniteSeries.RationalWordSliceAverage
import IPRADerivations.Algebra.FiniteSeries.RationalTraceFamily

/-! # Integral trace averages on homogeneous slices

Project a coordinate sum once, after combining all samples. Its
trace can come from scalar weights, vector weights or a separate
prefactor for every coordinate. The trace denominator need only
be positive and prime to the residue characteristic. -/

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

open RationalConvolutionLinear (integralFamily)

/-- The constant and positive-degree tests use the same value function. -/
def wordSliceSource (Ω : Set (Fm PTm n)) (p d L B a b c : PTm n) (y : PTm n → PTm n) : Prop :=
  ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) ∧
  (le one d ∈ Ω → liveWordSlice Ω p d L B a b c y)

theorem word_slice_of_trace_samples (max : Maximal Consistent Ω) (p d L B a b c h r s : PTm n)
    (y : PTm n → PTm n) (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hs : ([] : List (Fm PTm n)) ⊢[PRAAx] le one s)
    (cop : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p s)) :
    let valid := fun e => word d L e d ∈ Ω
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm n),
      (y zero ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
      integralFamily g p u T (succ s) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm n),
        (d ≐ b*j) ∈ Ω ∧ coefficients p W T ∈ Ω ∧
        integralFamily f p A T (wordBlock d L) ∈ Ω ∧
        ∀ e, valid e →
          ∃ u : PTm n,
            (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
            wordPowerTerms f (sampleTrace g) d L W A T B a e d (pw c j) (pairT s u) ∈ Ω) →
    wordSliceSource Ω p d L B a b c y := by
  intro valid N hh unit constant grid
  have nil : Uses Ω [] := by simp [Uses]
  have project (e T u : PTm n) (g : PTm 2)
      (value : (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω) :
      (y e ≐ unitWeight (RationalFiniteSum.sum (sampleTrace g) T (pairT s u)) N) ∈ Ω :=
    close max (prepend value nil) (Prf.hyp0.eqTrans
      (RationalAlgebra.multiply_congr (rational_trace_sum _ _ _ _) (.eqRefl _)))
  constructor
  · intro hd
    refine integral_slice_average max p h r _ hp hh unit ?_
    obtain ⟨g,T,u,value,terms⟩ := constant hd
    exact ⟨sampleTrace g,T,pairT s u,project _ _ _ _ value,
      close max (prepend terms nil)
        (integral_sample_traces g _ _ _ _ hp.wk hs.wk cop.wk .hyp0)⟩
  intro hd
  refine live_slice_of_average max p d L B a b c h r y hp hh unit ?_
  intro live
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid hd live
  refine ⟨f,sampleTrace g,W,A,T,j,deg,hw,ha,?_⟩
  intro e w
  obtain ⟨u,value,terms⟩ := read e w
  exact ⟨pairT s u,project _ _ _ _ value,terms⟩

theorem word_slice_of_trace_average (max : Maximal Consistent Ω) (p d L B a b c h r s : PTm n)
    (y : PTm n → PTm n) (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hs : ([] : List (Fm PTm n)) ⊢[PRAAx] le one s)
    (cop : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p s)) :
    let valid := fun e => word d L e d ∈ Ω
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm n),
      (y zero ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
      integralFamily g p u T (succ s) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (f g : PTm 2) (W A T j : PTm n),
        (d ≐ b*j) ∈ Ω ∧ integralRows p W T (succ s) ∈ Ω ∧
        integralFamily f p A T (wordBlock d L) ∈ Ω ∧
        ∀ e, valid e →
          ∃ u : PTm n,
            (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
            vectorWordTerms f g d L W A T B a e d (pw c j) u s ∈ Ω) →
    wordSliceSource Ω p d L B a b c y := by
  intro valid N hh unit constant grid
  have nil : Uses Ω [] := by simp [Uses]
  refine word_slice_of_trace_samples max p d L B a b c h r s y hp hs cop hh unit constant ?_
  intro hd live
  obtain ⟨f,g,W,A,T,j,deg,hw,ha,read⟩ := grid hd live
  refine ⟨f,g,traceWeights W T s,A,T,j,deg,?_,ha,?_⟩
  · exact close max (prepend hw nil) (integral_trace_weights _ _ _ _ hp.wk hs.wk cop.wk .hyp0)
  intro e w
  obtain ⟨u,value,terms⟩ := read e w
  exact ⟨u,value,close max (prepend terms nil)
    (trace_word_terms f g _ _ _ _ _ _ _ _ _ _ _ _ .hyp0)⟩

theorem word_slice_of_matrix_average (max : Maximal Consistent Ω) (p d L B a b c h r s : PTm n)
    (y : PTm n → PTm n) (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hs : ([] : List (Fm PTm n)) ⊢[PRAAx] le one s)
    (cop : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p s)) :
    let valid := fun e => word d L e d ∈ Ω
    let N := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → ∃ (g : PTm 2) (T u : PTm n),
      (y zero ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
      integralFamily g p u T (succ s) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ (g : PTm 2) (A T j : PTm n),
        (d ≐ b*j) ∈ Ω ∧
        integralMatrices p A T (succ s) (wordBlock d L) ∈ Ω ∧
        ∀ e, valid e →
          ∃ u : PTm n,
            (y e ≐ unitWeight (rationalTrace (coordinateSum g T (succ s) u) s) N) ∈ Ω ∧
            matrixWordTerms g s d L A T B a e d (pw c j) u ∈ Ω) →
    wordSliceSource Ω p d L B a b c y := by
  intro valid N hh unit constant grid
  have nil : Uses Ω [] := by simp [Uses]
  refine word_slice_of_trace_samples max p d L B a b c h r s y hp hs cop hh unit constant ?_
  intro hd live
  obtain ⟨g,A,T,j,deg,ha,read⟩ := grid hd live
  let C := traceFamilyData s A (wordBlock d L)
  refine ⟨traceFamily,g,unitWeights T,C,T,j,deg,close max nil
    (unit_weights_integral _ _ hp),?_,?_⟩
  · exact close max (prepend ha nil) (integral_trace_family _ _ _ _ _ hp.wk hs.wk cop.wk .hyp0)
  intro e w
  obtain ⟨u,value,terms⟩ := read e w
  have ctx := prepend w (prepend terms nil)
  exact ⟨u,value,close max ctx (matrix_trace_terms g _ _ _ _ _ _ _ _ _ _ _
    (item ctx 0) (le_refl d) (item ctx 1))⟩

#print axioms word_slice_of_trace_samples
#print axioms word_slice_of_matrix_average
#print axioms word_slice_of_trace_average

end LeanProofs.IPRA.Algebra.FiniteSeries
