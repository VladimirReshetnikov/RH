import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceLogNode

/-! Invariance of the arithmetic prefix and the logarithm under a
change of factorial denominators. At every positive active index
the normalized prime rows have the same Euler weight. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrefixExtension

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceLogNode (logPoint common_log_readback)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinPrimeRows
  (primeRow normalizedBody panelMass sourceMass source_mass_positive normalizedPrefix
    split_prime_row normalize_natural_sum)
open PrimeRemainderMellinPrimeTranspose (first_radius_zero)
open PrimeRemainderMellinPrimeWeight (normalized_prime_at_euler_clock)
open PrimeRemainderRationalCutoffMonotonicity (body parameters subst_parameters)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_eq (a b m H L : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hH : Γ ⊢[PRAAx] le (m*(a+b)) H) (hL : Γ ⊢[PRAAx] le (m*(a+b)) L) :
    Γ ⊢[PRAAx] logPoint a b m H ≐ logPoint a b m L := by
  have read (h : PTm n) (hh : Γ ⊢[PRAAx] le (m*(a+b)) h) :
      Γ ⊢[PRAAx] logPoint a b m h ≐
        RationalGaussianEmbedding.embed (RationalHarmonicInterval.interval a b m) :=
    (common_log_readback a b m h ha).eqTrans
      (RationalGaussianEmbedding.embed_congr (RationalHarmonicInterval.at_common a b m h hh))
  exact (read H hH).eqTrans (read L hL).eqSymm

variable (s : SmoothingData) (X H : PTm 1)

def replace : SmoothingData := { s with cutoff := X, horizon := H }

def covered (x k l : PTm n) : Fm PTm n :=
  scalarAt s.mesh x ≐ GammaEulerConstantName.mesh l ⋏
  le k (scalarAt s.cutoff x) ⋏ le k (scalarAt X x) ⋏
  le (GammaEulerConstantName.mesh l*k) (scalarAt s.horizon x) ⋏
  le (GammaEulerConstantName.mesh l*k) (scalarAt H x)

ipra_subst covered [subst_scalarAt,GammaEulerConstantName.mesh]
ipra_subst panelMass [sourceMass,subst_scalarAt]

theorem prime_eq (i x k l : PTm n) (h : Γ ⊢[PRAAx] covered s X H x k l)
    (hi : Γ ⊢[PRAAx] le one i) (hik : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] primeRow s i x ≐ primeRow (replace s X H) i x := by
  unfold covered at h
  ipra_rcases h as ⟨mesh,cut,cut',height,height'⟩
  have step := mul_le_mul_left (GammaEulerConstantName.mesh l) hik
  exact (normalized_prime_at_euler_clock s l i x hi (le_trans hik cut) mesh
    (le_trans step height)).eqTrans (normalized_prime_at_euler_clock (replace s X H) l i x hi
      (le_trans hik cut') mesh (le_trans step height')).eqSymm

theorem row_eq (i x a b k l : PTm n) (h : Γ ⊢[PRAAx] covered s X H x k l)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hik : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] inst2 (normalizedBody (body (arithmeticCoefficient s))) i
        (pairT (parameters one a b x) (panelMass s a b x)) ≐
      inst2 (normalizedBody (body (arithmeticCoefficient (replace s X H)))) i
        (pairT (parameters one a b x) (panelMass (replace s X H) a b x)) := by
  ipra_rcases zero_or_succ i as hz | hi with [h,ha,hb,hik]
  · ipra_rw [hz]
    exact (first_radius_zero s a b x ha hb).eqTrans
      (first_radius_zero (replace s X H) a b x ha hb).eqSymm
  · have pos := Common.one_le_of_pos hi
    exact (split_prime_row s a b i x ha hb pos).eqTrans
      ((qmul_congr (prime_eq s X H i x k l h pos hik) (.eqRefl _)).eqTrans
        (split_prime_row (replace s X H) a b i x ha hb pos).eqSymm)

theorem prefix_eq (x a b k l : PTm n) (h : Γ ⊢[PRAAx] covered s X H x k l)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] normalizedPrefix s a b k x ≐ normalizedPrefix (replace s X H) a b k x := by
  have read (t : SmoothingData) :=
    normalize_natural_sum (body (arithmeticCoefficient t)) (succ k) (parameters one a b x)
      (panelMass t a b x) (positive_product _ _ (positive_product _ _ (source_mass_positive t x) ha) hb)
  refine (read s).eqSymm.eqTrans (Prf.eqTrans ?_ (read (replace s X H)))
  ipra_qsum_congr [hi] with [h,ha,hb] using [subst_parameters,subst_panelMass]
  ipra_scope i sh Δ shifting [x,a,b,k,l]
  exact row_eq s X H i x' a' b' k' l' h ha hb (Order.le_of_lt_succ hi)

#print axioms log_eq
#print axioms prefix_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrefixExtension
