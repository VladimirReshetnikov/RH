import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedComparatorHarmonicRetiming

/-! The actual harmonic logarithm of an integer at the first occupied
geometric row lies between the logarithms of that row and its predecessor,
with explicit finite observation errors. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryLogarithm

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (crossing primeHinge prime_entry_power_bracket)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRationalLogarithm (source)
open GaussianHarmonicLogarithmName (sample clock)
open GaussianRationalNaturalScale (natScale)
open GaussianNamedPositiveExponentialOrder (real_order_at scalar_coordinate_distance)
open RationalValueBounds (upper upper_congr upper_of_radius upper_two_errors_same upper_triangle_same radius_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem harmonic_order (l a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] source a b) (hc : Γ ⊢[PRAAx] source c d)
    (h : Γ ⊢[PRAAx] le (a*d) (b*c)) :
    Γ ⊢[PRAAx] upper (fstT (sample l a b)) (fstT (sample l c d)) two (unit l) := by
  let F := GaussianPositiveRationalLogarithm.logF
  let H := GaussianHarmonicLogarithmName.nameF
  let x := GaussianPositiveRationalLogarithm.data a b
  let y := GaussianPositiveRationalLogarithm.data c d
  let u := GaussianHarmonicLogarithmName.data a b
  let v := GaussianHarmonicLogarithmName.data c d
  have old := GaussianPositiveRationalLogarithmOrder.logarithm_order a b c d ha hc h
  have left := GaussianNameEquivalence.cross_symm F H x u
    (GaussianHarmonicLogarithmName.cross_original a b ha)
  have right := GaussianHarmonicLogarithmName.cross_original c d hc
  have atH := GaussianNamedRealOrderTransport.transport H F F H u x y v left right old
  exact upper_two_errors_same (unit_positive l) (real_order_at H H u v l l atH)

theorem integer_log_sample (l t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] sample l t one ≐ ComplexPhase.logSample (clock l) t := by
  let Q := GammaEulerConstantName.mesh (clock l)
  have e := RetainedComparatorHarmonicRetiming.harmonic_log_as_interval t Q ht
  exact (GaussianHarmonicLogarithmName.sample_at l t one).eqTrans
    e.eqSymm

theorem prime_entry_log_bracket (grid : Grid) (horizon p : PTm 1) (x l : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let t := scalarAt p x
    let lo := E*pred j
    let hi := E*j
    let step := sample l (succ S) S
    let log := ComplexPhase.logSample (clock l) t
    Γ ⊢[PRAAx] upper (fstT (natScale lo step)) (fstT log) (two+two*lo) (unit l) ⋏
      upper (fstT log) (fstT (natScale hi step)) (two+two*hi) (unit l) := by
  intro j S E t lo hi step log
  let U := succ S
  have hs : Γ ⊢[PRAAx] source U S := .andI (Common.one_le_succ S) hS
  have ht : Γ ⊢[PRAAx] source t one := .andI hp (le_refl one)
  have powers := prime_entry_power_bracket grid horizon p x hp hj
  have upperCross : Γ ⊢[PRAAx] le (t*pw S hi) (one*pw U hi) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm powers.andE₁
  have lowerCross : Γ ⊢[PRAAx] le (pw U lo*one) (pw S lo*t) :=
    le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) powers.andE₂
  have hP := unit_positive (Γ := Γ) l
  have lob := harmonic_order l (pw U lo) (pw S lo) t one
    (GaussianHarmonicLogarithmPower.power_source U S lo hs) ht lowerCross
  have hib := harmonic_order l t one (pw U hi) (pw S hi) ht
    (GaussianHarmonicLogarithmPower.power_source U S hi hs) upperCross
  have lp (m : PTm n) := scalar_coordinate_distance _ _ _ _ hP
    (GaussianHarmonicLogarithmPower.finite_sample_error l U S m hs)
  have ll := upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _ (lp lo))
  have hh := upper_of_radius _ _ _ _ (lp hi)
  have v := congrFst (integer_log_sample l t hp)
  exact .andI
    (upper_congr (.eqRefl _) v (add_comm _ _) (.eqRefl _) (upper_triangle_same hP ll lob))
    (upper_congr v (.eqRefl _) (.eqRefl _) (.eqRefl _) (upper_triangle_same hP hib hh))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryLogarithm
