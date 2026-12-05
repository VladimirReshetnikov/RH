import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterRow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! The original finite center sum has an explicit cofinal point-one
comparison, with its actual quadratic twists and normalization. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianExponentialReference (dyadic_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower lower_from_representation inverse_bound)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterObservation (retainedObservation principalObservation baseObservation base_retained
  base_principal center rowBody)
open PrimeRemainderCenterClock (comparisonClock subst_comparison_clock retained_later actual_base_later)
open PrimeRemainderCenterRow (row_at)
open PrimeRemainderTwistOrdinal (table)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowParameter (s q d J T : PTm n) : PTm n := pairT (pairT q d) (pairT (pairT J s) T)

ipra_subst rowParameter [subst_pairT]

private def liveTable (q d T : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ (count q))) ⟶ lt (entry (Syn.shift T) (var 0)) (Syn.shift (count (q*d))))

private theorem compared_rows (p q d J T s t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hT : Γ ⊢[PRAAx] liveTable q d T)
    (hs : Γ ⊢[PRAAx] le (comparisonClock p q J) s) (ht : Γ ⊢[PRAAx] le (comparisonClock p q J) t) :
    Γ ⊢[PRAAx] termsDistance rowBody rowBody (succ (count q)) (rowParameter s q d J T)
      (rowParameter t q d J T) two (unit p) := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let L := lt i (sh (succ (count q)))
  let Δ := L :: Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] L := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt i (succ (count (sh q))) := by
    simpa only [L,sh,Syn.shift,PTm.subst_succ,subst_count] using row
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (LeanProofs.IPRA.Order.shift_one_le hq).wk
  have hd' : Δ ⊢[PRAAx] sh d ≐ succ (pred (sh d)) := (Common.pos_shift hd).wk
  have hQ := Common.pos_mul (Common.pos_of_one_le hq') hd'
  have clockS : Δ ⊢[PRAAx] le (comparisonClock (sh p) (sh q) (sh J)) (sh s) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_le,subst_comparison_clock] using hs.shift.wk (ψ := L)
  have clockT : Δ ⊢[PRAAx] le (comparisonClock (sh p) (sh q) (sh J)) (sh t) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_le,subst_comparison_clock] using ht.shift.wk (ψ := L)
  have trueTwist : Δ ⊢[PRAAx] lt (entry (sh T) i) (count (sh q*sh d)) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,subst_count] using Prf.impE hT.allOpen.wk row
  have a := retained_later (sh p) (sh q*sh d) (entry (sh T) i) (sh J) (sh s) (sh t) hQ trueTwist
    (le_trans (le_add_right _ _) clockS) (le_trans (le_add_right _ _) clockT)
  have b := actual_base_later (sh p) (sh q) i (sh J) (sh s) (sh t) hq' hi clockS clockT
  let S := rowParameter (sh s) (sh q) (sh d) (sh J) (sh T)
  let U := rowParameter (sh t) (sh q) (sh d) (sh J) (sh T)
  let W := unit (sh p)
  let zS := qsub (retainedObservation (sh s) (sh q*sh d) (entry (sh T) i) (sh J))
    (baseObservation (sh s) (sh q) i (sh J))
  let zT := qsub (retainedObservation (sh t) (sh q*sh d) (entry (sh T) i) (sh J))
    (baseObservation (sh t) (sh q) i (sh J))
  have near : Δ ⊢[PRAAx] distanceBounded zS zT (one+one) W :=
    difference_distance _ _ _ _ one one W (unit_positive (sh p)) a b
  have left : Δ ⊢[PRAAx] inst2 rowBody i S ≐ zS := row_at (sh s) (sh q) (sh d) (sh J) (sh T) i
  have right : Δ ⊢[PRAAx] inst2 rowBody i U ≐ zT := row_at (sh t) (sh q) (sh d) (sh J) (sh T) i
  have result : Δ ⊢[PRAAx] distanceBounded (inst2 rowBody i S) (inst2 rowBody i U) two W :=
    distance_congr left.eqSymm right.eqSymm (by ipra_ring : Δ ⊢[PRAAx] one+one ≐ two) (.eqRefl W) near
  simpa only [S,U,W,Δ,L,i,sh,Syn.shift,subst_rowParameter,subst_unit,PTm.subst_succ,PTm.subst_zero,one,two] using result

private theorem constant_norm_reciprocal (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (reciprocal (naturalPoint (phi q))) one one := by
  let P := phi q
  let V := naturalPoint P
  have hphi : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor : Γ ⊢[PRAAx] lower V one one :=
    lower_from_representation V (radiusNumerator P) one one one (le_refl _) (le_refl _)
      (radius_represents P one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring))
        (Common.mul_le_mul hphi hphi))
  exact inverse_bound V one one (le_refl _) (le_refl _) floor

private theorem compare_centers (p q d J T s t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hT : Γ ⊢[PRAAx] liveTable q d T)
    (hs : Γ ⊢[PRAAx] le (comparisonClock p q J) s) (ht : Γ ⊢[PRAAx] le (comparisonClock p q J) t) :
    Γ ⊢[PRAAx] distanceBounded (center s q d J T) (center t q d J T) (two*succ (count q)) (unit p) := by
  let N := succ (count q)
  let P := sum rowBody N (rowParameter s q d J T)
  let Q := sum rowBody N (rowParameter t q d J T)
  let H := unit p
  let V := naturalPoint (phi q)
  have hH : Γ ⊢[PRAAx] le one H := unit_positive p
  have rows := compared_rows p q d J T s t hq hd hT hs ht
  have near : Γ ⊢[PRAAx] distanceBounded P Q (N*two) H :=
    sum_distance rowBody rowBody N _ _ two H hH rows
  have delta := difference_distance P Q qone qone (N*two) zero H hH near
    (distance_refl_zero qone H hH)
  have scale := distance_mul_left_one hH (constant_norm_reciprocal q hq) delta
  exact distance_congr (qmul_commutative (reciprocal V) (qsub P qone))
    (qmul_commutative (reciprocal V) (qsub Q qone))
    (by ipra_ring : Γ ⊢[PRAAx] one*(N*two+zero) ≐ two*N) (.eqRefl _) scale

private theorem subst_twist_table {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (table q d) = table (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [table,subst_sequence,subst_pairT,subst_count,PTm.subst_succ]

private theorem actual_table_live (q d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one) :
    Γ ⊢[PRAAx] liveTable q d (table q d) := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let L := lt i (sh (succ (count q)))
  let Δ := L :: Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] L := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt i (succ (count (sh q))) := by
    simpa only [L,sh,Syn.shift,PTm.subst_succ,subst_count] using row
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (LeanProofs.IPRA.Order.shift_one_le hq).wk
  have hd' : Δ ⊢[PRAAx] Primes.prime (sh d) := (AnalyticNumberTheory.Fermat.prime_shift hd).wk
  have ho' : Δ ⊢[PRAAx] par (sh d) ≐ one := (qc_shift_odd ho).wk
  have hc' : Δ ⊢[PRAAx] gcd (sh q) (sh d) ≐ one := (Gcd.shift_coprime hc).wk
  have live := PrimeRemainderTwistValidity.twist_table_live (sh q) (sh d) i hq' hd' ho' hc' hi
  simpa only [Δ,L,i,sh,Syn.shift,subst_twist_table,PTm.subst_mul,PTm.subst_succ,subst_count] using live.andE₁

/-- Pay the factor from the complete character sum and the original
principal comparison. -/
def centerClock (r q J : PTm n) : PTm n :=
  comparisonClock (r+binaryLength (two*succ (count q))) q J

/-- Any two original center observations beyond the paid clock agree
to one requested dyadic unit. All quadratic-twist rank guards are
discharged internally for the original positive coprime moduli. -/
theorem centers_at_precision (r q d J s t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hs : Γ ⊢[PRAAx] le (centerClock r q J) s) (ht : Γ ⊢[PRAAx] le (centerClock r q J) t) :
    Γ ⊢[PRAAx] distanceBounded (center s q d J (table q d)) (center t q d J (table q d))
      one (unit r) := by
  let A := two*succ (count q)
  let R := binaryLength A
  let p := r+R
  have scale : Γ ⊢[PRAAx] le A (unit R) := (binary_length_correct A).andE₁
  have h := compare_centers p q d J (table q d) s t hq
    (Common.pos_of_two_le (AnalyticNumberTheory.Mobius.prime_two hd)) (actual_table_live q d hq hd ho hc) hs ht
  exact dyadic_rescale scale (le_refl p) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterCofinality
