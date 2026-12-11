import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelCorrectionLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaChangedLevelEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTableMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalTwistOrdinal
import IPRADerivations.Core.BinderTactics

/-! Observe the selected inducing Taylor row and its Euler correction at
the same internal clock. Both original row types use the same comparison
with the finite detector table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEulerObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_dvd_left dvd_mul' dvd_self' dvd_le' dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelTaylorPrimeVertex (taylorF taylor_source_at_vertex)
open ChangedLevelNamedEulerQuotient (correctionF)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus multiply_at)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same distance_two_errors_same)
open GaussianRationalHorner (evaluate qmul qmul_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live)
open PrimeRemainderPrincipalTwistOrdinal (principal_twist_index)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)
open TwistThetaTableMargin (tableErrorDen)
open TwistThetaChangedLevelEuler (twist_level_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (q W h : PTm n) : PTm n := num 26+binaryLength (num 3*tableErrorDen q W h)

theorem clock_margin (q W h : PTm n) :
    Γ ⊢[PRAAx] le (num 3*tableErrorDen q W h) (unit (clock q W h)) :=
  le_trans (binary_length_correct (num 3*tableErrorDen q W h)).andE₁
    (GaussianExponentialReference.unit_monotone (le_add_left _ _))

/-- Read the primitive Taylor row at the exact clock used by the
correction and table comparison. -/
def primitiveObservation (q W h M N b J S H i j : PTm n) : PTm n :=
  let x := ChangedLevelTaylorPrimeVertex.data M b J S H i j
  let y := ChangedLevelTaylorQuotient.correctionData M N b S H i j
  ap2 taylorF (exponent (multiplyModulus taylorF correctionF x y) (clock q W h)) x

def correctionObservation (q W h M N b J S H i j : PTm n) : PTm n :=
  let x := ChangedLevelTaylorPrimeVertex.data M b J S H i j
  let y := ChangedLevelTaylorQuotient.correctionData M N b S H i j
  ap2 correctionF (exponent (multiplyModulus taylorF correctionF x y) (clock q W h)) y

/-- The original scheduled table satisfies the two Euler-related inputs
of the local detector margin at any admissible induced packet. -/
theorem induced_observations (q W h M N b o J K S H i j ks : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (divides : Γ ⊢[PRAAx] dvd M N) (ratio : Γ ⊢[PRAAx] le (quo N M) q)
    (hb : Γ ⊢[PRAAx] lt b (count M)) (ordinal : Γ ⊢[PRAAx] changedIndex M N b ≐ o)
    (hS : Γ ⊢[PRAAx] le one S) (realPart : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks)) :
    let L := primitiveObservation q W h M N b J S H i j
    let C := correctionObservation q W h M N b J S H i j
    Γ ⊢[PRAAx] lower C one (unit (two*q)) ⋏
      distanceBounded (qmul L C) (evaluate (FarRightSums.ownTable N o K ks) (centeredVertex K S H i j))
        one (tableErrorDen q W h) := by
  intro L C
  let m := quo N M
  let k := clock q W h
  let D := tableErrorDen q W h
  let z := centeredVertex K S H i j
  let value := evaluate (FarRightSums.ownTable N o K ks) z
  let x := ChangedLevelTaylorPrimeVertex.data M b J S H i j
  let y := ChangedLevelTaylorQuotient.correctionData M N b S H i j
  let p := exponent (multiplyModulus taylorF correctionF x y) k
  let f := ChangedLevelTaylorQuotient.productF
  let productData := ChangedLevelTaylorQuotient.productData M N b J S H i j
  let v := RetainedTaylorEvaluationName.data N o K z
  let v₀ := RetainedTaylorEvaluationName.data N (changedIndex M N b) K z
  have Mpos := Common.pos_of_one_le hM
  have Npos := Common.pos_of_one_le hN
  have aSmall := dvd_le' Mpos divides Npos
  have mpos := Division.le_quo_of_mul_le Mpos (le_congr (Common.mul_one_right M).eqSymm (.eqRefl N) aSmall)
  have later : Γ ⊢[PRAAx] le (num 26) p :=
    le_trans (le_add_right (num 26) _) (le_add_right k _)
  have norm : Γ ⊢[PRAAx] lower C one (unit (two*m)) :=
    ChangedLevelCorrectionLower.named_correction_lower p M m b i S j (S*H) S hM mpos hb later hS realPart hS
  have denominator := GaussianExponentialReference.unit_monotone (mul_le_mul_left two ratio)
  have factors := lower_mono C one (unit (two*m)) one (unit (two*q))
    (unit_positive _) (unit_positive _) (mul_le_mul_left one denominator) norm
  have wide : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans realPart (mul_le_mul_right i (by ipra_le!))
  have same := ChangedLevelTaylorQuotient.quotient_at_vertex M N b J K S H i j hM hN divides hb hS wide hr hj hJ hK
  have dataEq : Γ ⊢[PRAAx] v₀ ≐ v := congrPairT (congrPairT (.eqRefl N) ordinal) (.eqRefl _)
  have reflected : Γ ⊢[PRAAx] crossEquivalent taylorF f v productData :=
    cross_data_congr taylorF f _ _ _ _ dataEq (.eqRefl _) same
  have hU := unit_positive (Γ := Γ) k
  have comparison := distance_two_errors_same hU (cross_at taylorF f v productData k k reflected)
  have live := lt_congr ordinal (.eqRefl _) (changedIndex_live Mpos Npos divides hb).andE₁
  have chart := taylor_source_at_vertex N o K S H i j hN live hS wide hr hj hK
  have stored := RetainedTaylorEvaluationName.later_observation k (succ ks) N o K z chart stage
  have read := RetainedTaylorEvaluationName.scheduled_at (Γ := Γ) N o K (succ ks) z
  have actual := distance_congr read (RetainedTaylorEvaluationName.sample_at k N o K z).eqSymm
    (.eqRefl _) (.eqRefl _) stored
  have factorRead : Γ ⊢[PRAAx] ap2 f k productData ≐ qmul L C :=
    (multiply_at taylorF correctionF x y k).eqTrans
      (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have close : Γ ⊢[PRAAx] distanceBounded value (qmul L C) (num 3) (unit k) :=
    distance_congr (.eqRefl _) factorRead (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU actual comparison)
  have denpos : Γ ⊢[PRAAx] le one D := by ipra_pos using [D, tableErrorDen]
  have reduced := distance_radius_mono _ _ _ _ one D hU denpos
    (le_congr (.eqRefl _) (one_mul _).eqSymm (clock_margin q W h)) close
  exact .andI factors (distance_symmetric _ _ _ _ denpos reduced)

/-- Specialize the native observations to a retained ordinal in the
original detector table. -/
theorem retained_euler_observations (q d o W h J K S H i j ks : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (realPart : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks)) :
    let a := conductor q o
    let b := primitiveOrdinal q o
    let e := entry (table a d) b
    let L := primitiveObservation q W h (a*d) (q*d) e J S H i j
    let C := correctionObservation q W h (a*d) (q*d) e J S H i j
    Γ ⊢[PRAAx] lower C one (unit (two*q)) ⋏
      distanceBounded (qmul L C)
        (evaluate (FarRightSums.ownTable (q*d) (entry (table q d) o) K ks) (centeredVertex K S H i j))
        one (tableErrorDen q W h) := by
  intro a b e L C
  let M := a*d
  let N := q*d
  have packet : Γ ⊢[PRAAx] induces a b q o := selected_induces q o (Common.pos_of_one_le hq) ho
  unfold induces at packet
  ipra_rcases packet as ⟨ha, divides, hb, _⟩
  have apos := Common.pos_of_one_le ha
  have dpos := Common.pos_of_two_le (prime_two hp)
  have Mpos := Common.pos_mul apos dpos
  have arithmetic : Γ ⊢[PRAAx] q*d ≐ (a*d)*quo q a :=
    (congrMul (eq_of_dvd' apos divides) (.eqRefl d)).eqTrans (by ipra_ring)
  have copA := coprime_dvd_left apos divides cop
  have live := (twist_table_live a d b ha hp hodd copA (lt_of_lt_of_le hb (le_succ_self _))).andE₁
  have small := le_congr (twist_level_ratio a q d apos dpos).eqSymm (.eqRefl _)
    (Division.quo_le_self (x := q) apos)
  exact induced_observations q W h M N e (entry (table q d) o) J K S H i j ks
    (Common.one_le_of_pos Mpos) (Common.one_le_of_pos (Common.pos_mul (Common.pos_of_one_le hq) dpos))
    (dvd_of_eq' Mpos arithmetic) small live
    (PrimeRemainderTwistChangedLevel.selected_twist_index q d o hq hp hodd cop ho)
    hS realPart hr hj hJ hK stage

/-- Specialize the same observations to the final, principal row in the
original detector table. Its primitive source is the literal Legendre
rank at d. -/
theorem principal_euler_observations (q d W h J K S H i j ks : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (hS : Γ ⊢[PRAAx] le one S)
    (realPart : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks)) :
    let b := indexOfRaw d (legendreRaw d)
    let L := primitiveObservation q W h d (q*d) b J S H i j
    let C := correctionObservation q W h d (q*d) b J S H i j
    Γ ⊢[PRAAx] lower C one (unit (two*q)) ⋏
      distanceBounded (qmul L C)
        (evaluate (FarRightSums.ownTable (q*d) (entry (table q d) (count q)) K ks) (centeredVertex K S H i j))
        one (tableErrorDen q W h) := by
  intro b L C
  have dpos := Common.pos_of_two_le (prime_two hp)
  have ratio := Division.quo_eq_mul dpos (mul_comm q d)
  have divides := dvd_congr (mul_comm d q) (dvd_mul' dpos q (dvd_self' dpos))
  exact induced_observations q W h d (q*d) b (entry (table q d) (count q)) J K S H i j ks
    (Common.one_le_of_pos dpos) (Common.one_le_of_pos (Common.pos_mul (Common.pos_of_one_le hq) dpos))
    divides (le_congr ratio.eqSymm (.eqRefl _) (le_refl q)) (legendre_index_live d hp hodd).andE₁
    (principal_twist_index q d hq hp hodd).eqSymm hS realPart hr hj hJ hK stage

#print axioms induced_observations
#print axioms retained_euler_observations
#print axioms principal_euler_observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEulerObservation
