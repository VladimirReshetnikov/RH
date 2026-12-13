import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumCompanion

/-! The residual of the monic scalar relation is the last column error.
Every other column advances exactly. Thus a single approximate root
test per label covers all power sums up to the chosen horizon. -/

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

open TerminalIndexedCompanion (companion bit lookup next_column last_column subst_companion)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedColumn (compose_at)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalLatticeChart (integerMoments)
open GaussianRationalSeparatedDeflation (separation)

open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalIndexedCompanion (unit_column)

def scalarRead (P m y : PTm n) :=
  TerminalGeneratorReadback.value (TerminalInverseColumn.read (rows P m) m) m y
def rootTests (P B m D : PTm n) :=
  let y := entry (Syn.shift B) (var 0)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ distanceBounded
    (power y (Syn.shift m)) (scalarRead (Syn.shift P) (Syn.shift m) y) one (Syn.shift D))

ipra_subst scalarRead [subst_rows]
ipra_subst rootTests [Syn.shift_subst,Syn.subst_shift]

theorem exact_shift (P B m i j : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] cell (mul (W B m) (lift (companion P m) m) m) i j ≐ power (entry B i) (succ j) := by
  have w := (W_lookup B m i (succ j) hi hk).eqTrans
    (weight_upper _ _ _ (lt_congr (.eqRefl _) hb.eqSymm hi))
  refine (compose_at _ (next_column _ _ _ hj hk) hi hj hk).eqTrans ?_
  refine (compose_at _ (unit_column m _ hk) hi hk hk).eqTrans ?_
  exact (TerminalIndexedScale.right _ _ _ _ _ hi hk).eqTrans
    ((qmul_congr (.eqRefl _) w).eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_one_right _ (GaussianRationalReciprocal.power_canonical _ _))))

theorem root_entry (P B m i j D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rootTests P B m D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (entry B i) (cell (W B m) i j))
      (cell (mul (W B m) (lift (companion P m) m) m) i j) one D := by
  have w := (W_lookup B m i j hi hj).eqTrans
    (weight_upper _ _ _ (lt_congr (.eqRefl _) hb.eqSymm hi))
  have u := (qmul_congr (.eqRefl (entry B i)) w).eqTrans
    ((qmul_commutative _ _).eqTrans (power_succ _ _).eqSymm)
  ipra_cases (lt_or_le (succ j) m) as [early,last] with [hb,hi,hj,hd,h,u]
  · exact distance_congr u.eqSymm (exact_shift _ _ _ _ _ hb hi hj early).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hd (zero_le _) (distance_refl_zero _ _ hd))
  · have e := le_antisymm hj last
    have v := (compose_at (W B m) (last_column P m j hj e) hi hj (le_trans (Common.one_le_succ _) hi)).eqTrans
      (first_read _ _ _ _ hb hi)
    ipra_rw [e] at u
    ipra_specialize h at i as t with [hi] using [rootTests]
    exact distance_congr u.eqSymm v.eqSymm (.eqRefl _) (.eqRefl _) t

theorem eigen_of_roots (P B m D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] rootTests P B m D) :
    Γ ⊢[PRAAx] eigen B (companion P m) m D := by
  unfold eigen defect
  ipra_enter [hi,hj] with [hb,hd,h] using [subst_lift,subst_mul]
  exact root_entry _ _ _ _ _ _ hb hi hj hd h

theorem integer_of_roots (P B m C H Q N D : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P B m (spectralDemand m (one+C) H Q N D)) :
    Γ ⊢[PRAAx] integerMoments B m N D := by
  have t := companion_entries _ _ _ c
  exact integer_of_separation _ _ _ _ _ _ _ _ hb hh hq hd h sep t.andE₁ t.andE₂
    (eigen_of_roots _ _ _ _ hb (Common.one_le_mul _ _ (Common.one_le_succ _) hd) e)

#print axioms eigen_of_roots
#print axioms integer_of_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
