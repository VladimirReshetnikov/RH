import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightSums
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistChangedLevel
import IPRADerivations.Core.BinderTactics

/-! Apply the native changed-level Euler identity to the actual original
twisted detector row and its selected inducing row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaChangedLevelEuler

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_two_errors)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (evaluate)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_dvd_left dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelNamedEulerStep (rawF)
open ChangedLevelNamedEulerQuotient (productF sourceData targetData productData subst_sourceData cross_agreement)
open GeneratedExponentTables (count)
open PrimeRemainderTwistChangedLevel (selected_twist_index)
open ChangedLevelTaylorPrimeVertex (taylorF taylor_source_at_vertex)
open QuadraticRightBoxGrid (centeredVertex)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The extra primes in the correction are indexed by the original quotient. -/
theorem twist_level_ratio (a q d : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] quo (q*d) (a*d) ≐ quo q a :=
  (congrAp2 quoF (mul_comm q d) (mul_comm a d)).eqTrans (Division.quo_mul_mul ha hd)

private theorem selected_twist_live (q d o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let a := conductor q o
    let j := primitiveOrdinal q o
    Γ ⊢[PRAAx] le one (a*d) ⋏ dvd (a*d) (q*d) ⋏ lt (entry (table a d) j) (count (a*d)) := by
  intro a j
  have packet : Γ ⊢[PRAAx] induces a j q o := selected_induces q o (Common.pos_of_one_le hq) ho
  unfold induces at packet
  ipra_rcases packet as ⟨ha, hdiv, hj, _⟩
  have ha' := Common.pos_of_one_le ha
  have hM := Common.pos_mul ha' (Common.pos_of_two_le (prime_two hp))
  have arithmetic : Γ ⊢[PRAAx] q*d ≐ (a*d)*quo q a :=
    (congrMul (eq_of_dvd' ha' hdiv) (.eqRefl d)).eqTrans (by ipra_ring)
  have hj' := lt_of_lt_of_le hj (le_succ_self _)
  have cop' := coprime_dvd_left ha' hdiv cop
  have alive := (twist_table_live a d j ha hp hodd cop' hj').andE₁
  exact .andI (Common.one_le_of_pos hM) (.andI (dvd_of_eq' hM arithmetic) alive)

/-- The raw named value of the original retained twisted detector row
is the selected row's raw value times its exact finite Euler correction. -/
theorem retained_euler_cross (q d o α β tpos tneg den R stride : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (parameters : Γ ⊢[PRAAx] le one β ⋏ (le β ((two*stride)*α) ⋏
      (le one den ⋏ (GaussianRationalMetric.bounded (ComplexPhase.coefficient tpos tneg den) R one ⋏
        le one stride)))) :
    let a := conductor q o
    let j := primitiveOrdinal q o
    let i := entry (table a d) j
    Γ ⊢[PRAAx] crossEquivalent rawF productF
      (sourceData (q*d) (entry (table q d) o) α β tpos tneg den R stride)
      (productData (a*d) (q*d) i α β tpos tneg den R stride) := by
  intro a j i
  let M := a*d
  let N := q*d
  let target := entry (table q d) o
  have hN := Common.pos_mul (Common.pos_of_one_le hq) (Common.pos_of_two_le (prime_two hp))
  ipra_rcases (selected_twist_live q d o hq hp hodd cop ho) as ⟨hM, divides, alive⟩
  have start : Γ ⊢[PRAAx] RawCharacterStridedName.source M i α β tpos tneg den R stride :=
    .andI hM (.andI alive parameters)
  have same := selected_twist_index q d o hq hp hodd cop ho
  have sourceEq : Γ ⊢[PRAAx] targetData M N i α β tpos tneg den R stride ≐
      sourceData N target α β tpos tneg den R stride := by
    unfold targetData
    ipra_congr (sourceData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl N, same, .eqRefl α, .eqRefl β, .eqRefl tpos, .eqRefl tneg, .eqRefl den, .eqRefl R, .eqRefl stride]
      using [subst_sourceData]
  exact cross_data_congr rawF productF _ _ _ _ sourceEq (.eqRefl _)
    (cross_agreement M N i α β tpos tneg den R stride hN divides start)

/-- At an original report vertex the actual twisted Taylor name agrees
with the selected Taylor name multiplied by the correction. -/
theorem retained_taylor_euler_at_vertex (q d o J K S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8)) :
    let a := conductor q o
    let b := primitiveOrdinal q o
    Γ ⊢[PRAAx] crossEquivalent taylorF ChangedLevelTaylorQuotient.productF
      (ChangedLevelTaylorPrimeVertex.data (q*d) (entry (table q d) o) K S H i j)
      (ChangedLevelTaylorQuotient.productData (a*d) (q*d) (entry (table a d) b) J S H i j) := by
  intro a b
  let M := a*d
  let N := q*d
  let k := entry (table a d) b
  let u := ChangedLevelExponentPacket.changedIndex M N k
  let v := entry (table q d) o
  let z := centeredVertex K S H i j
  have hN := Common.one_le_of_pos (Common.pos_mul
    (Common.pos_of_one_le hq) (Common.pos_of_two_le (prime_two hp)))
  ipra_rcases (selected_twist_live q d o hq hp hodd cop ho) as ⟨hM, divides, alive⟩
  have e := selected_twist_index q d o hq hp hodd cop ho
  have dataEq : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.data N u K z ≐
      RetainedTaylorEvaluationName.data N v K z := by
    unfold RetainedTaylorEvaluationName.data
    exact congrPairT (congrPairT (.eqRefl _) e) (.eqRefl _)
  exact cross_data_congr taylorF ChangedLevelTaylorQuotient.productF _ _ _ _ dataEq (.eqRefl _)
    (ChangedLevelTaylorQuotient.quotient_at_vertex M N k J K S H i j hM hN divides alive hS hl hr hj hJ hK)

/-- The finite table in the local-net test inherits the Euler identity
at its literal observation stage, with an explicit dyadic error. -/
theorem retained_table_euler_at_vertex (q d o J K S H i j ks r s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8)) (hrs : Γ ⊢[PRAAx] le r s)
    (clock : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ ks)) :
    let a := conductor q o
    let b := primitiveOrdinal q o
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (FarRightSums.ownTable (q*d) (entry (table q d) o) K ks) (centeredVertex K S H i j))
      (ap2 ChangedLevelTaylorQuotient.productF s
        (ChangedLevelTaylorQuotient.productData (a*d) (q*d) (entry (table a d) b) J S H i j))
      (num 3) (unit r) := by
  intro a b
  let N := q*d
  let v := entry (table q d) o
  let z := centeredVertex K S H i j
  let x := ChangedLevelTaylorPrimeVertex.data N v K S H i j
  let y := ChangedLevelTaylorQuotient.productData (a*d) N (entry (table a d) b) J S H i j
  let f := ChangedLevelTaylorQuotient.productF
  let U := ap2 taylorF r x
  let V := ap2 f s y
  have hP := Common.one_le_of_pos (Common.pos_mul
    (Common.pos_of_one_le hq) (Common.pos_of_two_le (prime_two hp)))
  have hRow := (twist_table_live q d o hq hp hodd cop (lt_of_lt_of_le ho (le_succ_self _))).andE₁
  have hSrc := taylor_source_at_vertex N v K S H i j hP hRow hS hl hr hj hK
  have name := retained_taylor_euler_at_vertex q d o J K S H i j hq hp hodd cop ho hS hl hr hj hJ hK
  have hUnit := unit_positive (Γ := Γ) r
  have close : Γ ⊢[PRAAx] distanceBounded U V two (unit r) :=
    distance_two_errors U V _ _ _ hUnit (unit_positive s) hUnit
      (le_refl _) (GaussianExponentialReference.unit_monotone hrs) (cross_at taylorF f x y r s name)
  have observed := RetainedTaylorEvaluationName.later_observation r (succ ks) N v K z hSrc clock
  have read := RetainedTaylorEvaluationName.scheduled_at (Γ := Γ) N v K (succ ks) z
  have atTable := distance_congr read
    (RetainedTaylorEvaluationName.sample_at r N v K z).eqSymm (.eqRefl _) (.eqRefl _) observed
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ U V _ _ _ hUnit atTable close)

#print axioms twist_level_ratio
#print axioms retained_euler_cross
#print axioms retained_taylor_euler_at_vertex
#print axioms retained_table_euler_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaChangedLevelEuler
