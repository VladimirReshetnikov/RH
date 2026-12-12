import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealDirichletStep
import IPRADerivations.Analysis.Series.Harmonic.GaussianHarmonicPrefixDistance
import IPRADerivations.Core.OrderTactics

/-! Differentiate the actual finite varying-real Dirichlet prefix.
The mesh error grows only polynomially in the dyadic cutoff height. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealPrefixStep

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimePrefix (prefixData source_row subst_prefixData)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open GaussianRationalMetric (distanceBounded subst_qnegative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderRealDirichletStep (retained_row_step)
open PrimeRemainderRealWeightStep (weightFloor)
open PrincipalRightRawDifference (adjacentQuotient)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev rawBody := CorrectedCharacterWeightedTail.body
private abbrev logBody := RawCharacterFractionalLogWeight.body

private theorem subst_weight_floor {m : ℕ} (σ : Fin n → PTm m) (p b D : PTm n) :
    Syn.subst σ (weightFloor p b D) = weightFloor (Syn.subst σ p) (Syn.subst σ b) (Syn.subst σ D) := by
  simp [weightFloor,RawCharacterRealWeightAgreement.rawClock,RawCharacterRealWeightAgreement.comparisonBit]

/-- At any strict-right real step, both finite values use the same
literal cutoff and observation clocks. The first weighted moment is
read with the original negative derivative sign. -/
theorem retained_prefix_step (q o c K p a b u v den D B N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K) :
    let U := unit p
    let x := RawCharacterFractionalLogWeight.data q o c K p p a b u v den one
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (shortPrefix N q o c K p a b u v den)
      (shortPrefix N q o c K p (a*D+b) (b*D) u v den) D)
      (GaussianRationalMetric.qnegative (sum logBody N x))
      (num 34*(D*D)*N+(two*((B*B)*U+num 14*(D*D)))*(one+B)) (D*U) := by
  intro U x
  let k := radiusPoint D one
  let L := prefixData q o c K p (a*D+b) (b*D) u v den
  let R := prefixData q o c K p a b u v den
  let F := multiplyBody (differenceBody rawBody rawBody)
  let G := negativeBody logBody
  let A := num 34*(D*D)
  let C := two*((B*B)*U+num 14*(D*D))
  let E := D*U
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos
  have rows : Γ ⊢[PRAAx] PrimeRemainderHarmonicDistance.liveRows F G N (pairT k (pairT L R)) x A C E := by
    ipra_enter [hi] with [hq' := hq, ho' := ho, hc' := hc, hp' := hp, hb' := hb, ha' := ha,
      hden' := hden, hD' := hD, hN' := hN, hBD' := hBD, hK' := hK] using
      [subst_count, PTm.subst_num, subst_unit, subst_weight_floor]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    let left := prefixData (sh q) (sh o) (sh c) (sh K) (sh p) (sh a*sh D+sh b) (sh b*sh D)
      (sh u) (sh v) (sh den)
    let right := prefixData (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let log := RawCharacterFractionalLogWeight.data (sh q) (sh o) (sh c) (sh K) (sh p) (sh p)
      (sh a) (sh b) (sh u) (sh v) (sh den) one
    let k' := radiusPoint (sh D) one
    have near := retained_row_step (sh q) (sh o) (sh c) (sh K) (sh p) (succ i) (sh a) (sh b)
      (sh u) (sh v) (sh den) (sh D) (sh B) hq' ho' hc' hp' (by ipra_pos)
      hb' ha' hden' hD' (le_trans hi hN') hBD' hK'
    have readL := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a*sh D+sh b) (sh b*sh D)
      (sh u) (sh v) (sh den) i (Common.pos_of_one_le hq')
    have readR := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b)
      (sh u) (sh v) (sh den) i (Common.pos_of_one_le hq')
    have readLog := RawCharacterFractionalLogWeight.body_at (sh q) (sh o) (sh c) (sh K) (sh p) (sh p) (sh a)
      (sh b) (sh u) (sh v) (sh den) one i hq'
    have readDiff := (multiply_body_at (differenceBody rawBody rawBody) k' i (pairT left right)).eqTrans
      (qmul_congr (.eqRefl _) ((difference_body_at rawBody rawBody i left right).eqTrans (qsub_congr readL readR)))
    have neg : Δ ⊢[PRAAx] inst2 G i log ≐
        GaussianRationalMetric.qnegative (RawCharacterFractionalLogWeight.term (sh q) (sh o) (sh c)
          (sh K) (sh p) (sh p) (succ i) (sh a) (sh b) (sh u) (sh v) (sh den) one) := by
      simpa only [Δ,i,sh,Syn.shift,G,negativeBody,logBody,log,inst2,subst_qnegative] using negative_congr readLog
    have joined := distance_congr readDiff.eqSymm neg.eqSymm
      (by ipra_ring : Δ ⊢[PRAAx] (two*(num 17*(succ i*(sh D*sh D))+(sh B*sh B)*unit (sh p)+num 14*(sh D*sh D)))
        ≐ num 34*(sh D*sh D)*succ i+two*((sh B*sh B)*unit (sh p)+num 14*(sh D*sh D)))
      (by ipra_ring : Δ ⊢[PRAAx] succ i*sh D*unit (sh p) ≐ (sh D*unit (sh p))*succ i) near
    simpa only [Δ,i,sh,Syn.shift,k,L,R,A,C,E,U,left,right,log,k',x,subst_pairT,subst_prefixData,
      RawCharacterFractionalLogWeight.subst_data,subst_radiusPoint,subst_unit,one,two,PTm.subst_succ,
      PTm.subst_zero,PTm.subst_mul,PTm.subst_add,PTm.subst_num] using joined
  have cmp := PrimeRemainderHarmonicDistance.compare F G N (pairT k (pairT L R)) x A C E B hE hN rows
  have read := (sum_multiply (Γ := Γ) (differenceBody rawBody rawBody) k N (pairT L R)).eqTrans
    (qmul_congr (.eqRefl _) (finite_sum_difference rawBody rawBody N L R))
  exact distance_congr read (sum_negative logBody N x) (.eqRefl _) (.eqRefl _) cmp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealPrefixStep
