import IPRADerivations.Algebra.FiniteSeries.RationalWordSliceTrace
import IPRADerivations.Algebra.FiniteSeries.RationalCyclotomicFourier
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseWeights

/-! # Recover a homogeneous slice by vector averages or Fourier inversion

The Fourier test uses one integral matrix table on a slice. Each
word may choose its own channels, provided the chosen index is fixed
and its trace agrees with the value. -/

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

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalConvolutionLinear (integral_inverse_square_power)

theorem word_slice_of_vector_average (max : Maximal Consistent Ω) (p d L B m b c h r s : PTm n)
    (y : PTm n → PTm n) (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hs : ([] : List (Fm PTm n)) ⊢[PRAAx] le one s)
    (cop : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p s)) :
    let N := wordBlock d L
    let valid := fun e => word d L e d ∈ Ω
    let D := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ X V T j : PTm n, (d ≐ b*j) ∈ Ω ∧
        integralRows p X T (succ s) ∈ Ω ∧ integralMatrices p V T N (succ s) ∈ Ω ∧
        ∀ e, valid e →
          (y e ≐ vectorAverage s N X V T D
            (readParams d L B m e d (pw c j))) ∈ Ω) →
    wordSliceSource Ω p d L B m b c y := by
  intro N valid D hh unit constant grid
  have nil : Uses Ω [] := by simp [Uses]
  refine ⟨constant,?_⟩
  intro hd live
  obtain ⟨X,V,T,j,deg,hx,hv,read⟩ := grid hd live
  refine ⟨vectorAveragePrefactor s N X V T D,j,deg,?_,?_⟩
  · have ctx := prepend hx (prepend hv (prepend hh (prepend unit nil)))
    exact close max ctx (integral_vector_average_prefactor _ _ _ _ _ _ _
      hp.wk.wk.wk.wk hs.wk.wk.wk.wk cop.wk.wk.wk.wk
      (integral_inverse_square_power _ _ _ hp.wk.wk.wk.wk (item ctx 2) (item ctx 3)) (item ctx 0) (item ctx 1))
  intro e w
  have ctx := prepend w (prepend (read e w) nil)
  exact close max ctx ((item ctx 1).eqTrans
    (vector_average_word s d L X V T D _ _ e d _ (item ctx 0) (le_refl d)))

theorem word_slice_of_phase_average (max : Maximal Consistent Ω) (p d L B m b c h r s : PTm n)
    (y : PTm n → PTm n) (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hs : ([] : List (Fm PTm n)) ⊢[PRAAx] le one s)
    (cop : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p s)) :
    let N := wordBlock d L
    let valid := fun e => word d L e d ∈ Ω
    let D := pw (h*h) r
    le one h ∈ Ω → neg (dvd p h) ∈ Ω →
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ K V T j : PTm n, (d ≐ b*j) ∈ Ω ∧ integralMatrices p V T N (succ s) ∈ Ω ∧
        ∀ e, valid e →
          (y e ≐ phaseAverage s N K V T D
            (readParams d L B m e d (pw c j))) ∈ Ω) →
    wordSliceSource Ω p d L B m b c y := by
  intro N valid D hh unit constant grid
  refine word_slice_of_vector_average max p d L B m b c h r s y hp hs cop hh unit constant ?_
  intro hd live
  obtain ⟨K,V,T,j,deg,hv,read⟩ := grid hd live
  have nil : Uses Ω [] := by simp [Uses]
  refine ⟨phaseWeights (succ s) K T,V,T,j,deg,
    close max nil (integral_phase_weights _ _ _ _ hp),hv,?_⟩
  intro e w
  exact close max (prepend (read e w) nil) (Prf.hyp0.eqTrans
    (phase_average_as_vector s N K V T D _))

#print axioms word_slice_of_vector_average
#print axioms word_slice_of_phase_average

theorem word_slice_of_fourier_reads (max : Maximal Consistent Ω) (p d L B m b c s : PTm n)
    (y : PTm n → PTm n) (hp : ([] : List (Fm PTm n)) ⊢[PRAAx] prime p)
    (hs : ([] : List (Fm PTm n)) ⊢[PRAAx] le one s)
    (cop : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p s))
    (period : ([] : List (Fm PTm n)) ⊢[PRAAx] prime (succ s))
    (unit : ([] : List (Fm PTm n)) ⊢[PRAAx] neg (dvd p (succ s))) :
    let N := wordBlock d L
    let valid := fun e => word d L e d ∈ Ω
    ((d ≐ zero) ∈ Ω → integral p (y zero) ∈ Ω) →
    (le one d ∈ Ω → (∃ e, valid e ∧ (y e ≐ scalarZero) ∉ Ω) →
      ∃ a V j : PTm n,
        (d ≐ b*j) ∈ Ω ∧ lt a (succ s) ∈ Ω ∧ integralMatrices p V (succ s) N (succ s) ∈ Ω ∧
        ∀ e, valid e →
          ∃ Y : PTm n,
            (y e ≐ rationalTrace (entry Y a) s) ∈ Ω ∧
            cyclotomicReads (succ s) N V Y
              (readParams d L B m e d (pw c j)) ∈ Ω) →
    wordSliceSource Ω p d L B m b c y := by
  intro N valid constant grid
  have nil : Uses Ω [] := by simp [Uses]
  refine ⟨constant,?_⟩
  intro hd live
  obtain ⟨a,V,j,deg,ha,hv,read⟩ := grid hd live
  refine ⟨fourierPrefactor s N a V,j,deg,?_,?_⟩
  · exact close max (prepend hv nil)
      (integral_fourier_prefactor _ _ _ _ _ hp.wk hs.wk cop.wk unit.wk .hyp0)
  intro e w
  obtain ⟨Y,value,terms⟩ := read e w
  have ctx := prepend value (prepend terms (prepend w (prepend ha nil)))
  exact close max ctx ((item ctx 0).eqTrans
    (cyclotomic_prefactor_read s d L a V _ _ e d _ _ period.wk.wk.wk.wk
      (item ctx 3) (item ctx 2) (le_refl d) (item ctx 1)))

#print axioms word_slice_of_fourier_reads

end LeanProofs.IPRA.Algebra.FiniteSeries
