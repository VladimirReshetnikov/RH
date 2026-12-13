import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumCosts

/-! Iterate one sample residual by quantifier-free induction. Summing the
diagonal estimates gives a single precision for every requested trace. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric
  distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedMatrixAlgebra (matId matId_at rightMap_id_right rightMap_canonical)
open SpreadMatrixTrace (same read chain flip pre post assoc trace_eq cyclic tr diagonal diagonal_at)
open TerminalLatticePolynomial (inversePair subst_inversePair)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexedCompanion (unit)
open RationalGaussianEmbedding (embed)

open GaussianCharacteristicFactorBounds (entryBounds rowBounds entry_bound_at subst_entryBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianFactorBudget (power_monotone_length)
open TerminalGeneratorHankel (images power_at)

open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TerminalTraceGenerator (pure)
open TerminalTraceSamples (total)
open TerminalLatticeChart (integerMoments)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)

def spectralError (m S H j : PTm n) := pw (succ H) j * (m*S)
def budget (m S H N D : PTm n) := succ (m * spectralError m S H N) * D
def eigen (B X m D : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  defect (Syn.shift B) (Syn.shift X) (Syn.shift m) (var 0) (entry (Syn.shift B) (var 0)) (Syn.shift D))
ipra_subst spectralError
ipra_subst budget
ipra_subst eigen [Syn.shift_subst,Syn.subst_shift]

theorem spectral_pay (m S H j : PTm n) :
    Γ ⊢[PRAAx] le (m*S + H*spectralError m S H j) (spectralError m S H (succ j)) := by
  unfold spectralError
  ipra_rw [pw_succ]
  have p := mul_le_mul_right (m*S) (pw_one_le (Common.one_le_succ (Γ := Γ) H) j)
  ipra_le sl p

theorem spectral_powers (B X R m i y C U H N j D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C) (b : Γ ⊢[PRAAx] entryBounds R m U)
    (v : Γ ⊢[PRAAx] inversePair R (W B m) m m) (e : Γ ⊢[PRAAx] defect B X m i y D)
    (hy : Γ ⊢[PRAAx] bounded y H one) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] distanceBounded (cell (spectral B X R m j) i i) (power y j)
      (spectralError m (dualCap m C U N) H j) D := by
  ipra_induct_upto j (by trivial) using [subst_spectral,subst_spectralError]
  · exact distance_radius_mono_same hd (zero_le _)
      (distance_congr (spectral_start _ _ _ _ _ v hi).eqSymm (power_zero y).eqSymm
        (.eqRefl _) (.eqRefl _) (distance_refl_zero _ _ hd))
  · ipra_step [ih,hk] with [hi,hd,a,b,e,hy,hj] using [subst_entryBounds,subst_lift]
    ipra_scope k sh Δ shifting [y]
    have t := spectral_step _ _ _ _ _ _ _ _ _ hi hd e
      (dual_bound _ _ _ _ _ _ _ _ hi (le_trans (le_of_lt hk) hj) a b)
    have r := multiply_error _ _ _ _ _ _ hd hy ih
    have c := (qmul_commutative (Γ := Δ) y' (power y' k)).eqTrans (power_succ y' k).eqSymm
    exact distance_radius_mono_same hd (spectral_pay _ _ _ _)
      (distance_congr (.eqRefl _) c (.eqRefl _) (.eqRefl _)
        (distance_triangle_same _ _ _ _ _ _ hd t r))

theorem trace_error (B X R m C U H N j D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C) (b : Γ ⊢[PRAAx] entryBounds R m U)
    (v : Γ ⊢[PRAAx] inversePair R (W B m) m m) (e : Γ ⊢[PRAAx] eigen B X m D)
    (h : Γ ⊢[PRAAx] images B m H) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] distanceBounded (total (pure B m) m j) (embed (whole X m j))
      (m * spectralError m (dualCap m C U N) H j) D := by
  refine distance_congr (.eqRefl _) (spectral_trace B X R m j v) (.eqRefl _) (.eqRefl _) ?_
  unfold total tr
  ipra_qsum_dist (spectralError m (dualCap m C U N) H j) D [hi] with [hd,a,b,v,e,h,hj]
    using [subst_entryBounds,subst_lift,subst_inversePair]
  ipra_scope i sh Δ
  ipra_specialize h at i as hy with [hi] using [images]
  ipra_specialize e at i as t with [hi] using [eigen]
  rw [diagonal_at]
  exact distance_symmetric _ _ _ _ hd (distance_congr (.eqRefl _) (power_at _ _ _ _ hi).eqSymm
    (.eqRefl _) (.eqRefl _) (spectral_powers _ _ _ _ _ _ _ _ _ _ _ _ hi hd a b v t hy hj))

theorem spectral_final (m S H N j D : PTm n) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] le ((m * spectralError m S H j) * D) (one * budget m S H N D) := by
  have s := mul_le_mul_right D (mul_le_mul_left m (mul_le_mul_right (m*S)
    (pw_le_pw_exp (Common.one_le_succ H) hj)))
  unfold budget spectralError
  ipra_le sl s + sl (zero_le D)

theorem integer_of_eigen (B X R m C U H N D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (wholeX : Γ ⊢[PRAAx] integerMatrix X m)
    (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C) (b : Γ ⊢[PRAAx] entryBounds R m U)
    (v : Γ ⊢[PRAAx] inversePair R (W B m) m m) (h : Γ ⊢[PRAAx] images B m H)
    (e : Γ ⊢[PRAAx] eigen B X m (budget m (dualCap m C U N) H N D)) :
    Γ ⊢[PRAAx] integerMoments B m N D := by
  unfold integerMoments
  ipra_enter [hj] with [hd,wholeX,a,b,v,h,e] using
    [subst_integerMatrix,subst_entryBounds,subst_lift,subst_inversePair]
  ipra_scope j sh Δ shifting [m,X,H,N,C,U]
  have u := Common.one_le_mul _ _ (Common.one_le_succ
    (m' * spectralError m' (dualCap m' C' U' N') H' N')) hd
  have z := trace_error _ _ _ _ _ _ _ _ _ _ u a b v e h hj
  exact to_integer _ _ _ (whole_integer X' m' j wholeX)
    (distance_radius_mono _ _ _ _ _ _ u hd (spectral_final _ _ _ _ _ _ hj) z)

#print axioms spectral_powers
#print axioms integer_of_eigen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
