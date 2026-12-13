import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumInteger

/-! A bound for the entries of the generator matrix suffices for the
whole dual orbit. The index of the moment need never be fixed in advance. -/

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

open private delta_bound from IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse

def dualCap (m C U N : PTm n) := m * (pw (succ (m*C)) N * U)
ipra_subst dualCap

theorem dot_bound (A B m i j C U : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (a : Γ ⊢[PRAAx] entryBounds A m C)
    (b : Γ ⊢[PRAAx] entryBounds B m U) :
    Γ ⊢[PRAAx] bounded (cell (mul A B m) i j) (m*(C*U)) one := by
  refine bound_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_qsum_bound (C*U) one [hk] with [a,b,hi,hj]
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (entry_bound_at _ _ _ _ _ a hi hk) (entry_bound_at _ _ _ _ _ b hk hj))

theorem orbit_zero_bound (X m C : PTm n) :
    Γ ⊢[PRAAx] entryBounds (lift (orbit X m zero) m) m (pw (succ (m*C)) zero) := by
  have z : Γ ⊢[PRAAx] orbit X m zero ≐ unit m := TerminalIndexedLattice.start _ _ _
  ipra_rw [z,pw_zero] using [subst_lift,subst_entryBounds]
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] using [subst_lift,TerminalIndexedCompanion.subst_unit]
  exact bound_congr ((read (TerminalLatticeJoint.lift_unit _) hi hj).eqTrans
    (matId_at _ _ _ hi hj)).eqSymm (.eqRefl _) (.eqRefl _) (delta_bound _ _)

theorem orbit_succ_bound (X m C j : PTm n) (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C)
    (b : Γ ⊢[PRAAx] entryBounds (lift (orbit X m j) m) m (pw (succ (m*C)) j)) :
    Γ ⊢[PRAAx] entryBounds (lift (orbit X m (succ j)) m) m (pw (succ (m*C)) (succ j)) := by
  have u : Γ ⊢[PRAAx] le (m*(C*pw (succ (m*C)) j)) (pw (succ (m*C)) (succ j)) := by
    ipra_rw [pw_succ]
    ipra_le sl (zero_le (pw (succ (m*C)) j))
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [a,b,u] using [subst_lift,subst_entryBounds]
  ipra_scope [i,l] sh Δ shifting [X,m,j]
  exact bounded_radius_mono_one u (bound_congr
    (read (TerminalLatticeSpan.next X' (unit m') m' j') hi hj) (.eqRefl _) (.eqRefl _)
    (dot_bound _ _ _ _ _ _ _ hi hj a b))

theorem orbit_bound (X m C j : PTm n) (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C) :
    Γ ⊢[PRAAx] entryBounds (lift (orbit X m j) m) m (pw (succ (m*C)) j) := by
  ipra_binduct_upto j using [subst_entryBounds,subst_lift,subst_orbit]
  · exact orbit_zero_bound _ _ _
  · ipra_step [ih,_hj] with [a] using [subst_entryBounds,subst_lift,subst_orbit]
    exact orbit_succ_bound _ _ _ _ a ih

theorem dual_bound (X R m C U N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] le j N) (a : Γ ⊢[PRAAx] entryBounds (lift X m) m C)
    (b : Γ ⊢[PRAAx] entryBounds R m U) :
    Γ ⊢[PRAAx] colBound (dualPower X R m j) m i (dualCap m C U N) := by
  have u := mul_le_mul_left m (mul_le_mul_right U
    (power_monotone_length (succ (m*C)) j N (Common.one_le_succ _) hj))
  have h := orbit_bound X m C j a
  unfold colBound
  ipra_enter [hk] with [hi,h,b,u] using [subst_entryBounds,subst_lift]
  exact bounded_radius_mono_one u (dot_bound _ _ _ _ _ _ _ hk hi h b)

#print axioms orbit_bound
#print axioms dual_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
