import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeLiteralTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrincipalEulerTarget

/-! Transfer the native Dirichlet comparison for an inducing character
through the Euler correction to the tested nonprincipal table row. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedEulerTarget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_dvd_left dvd_le')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelNamedEulerQuotient (correctionF)
open ChangedLevelTaylorPrimeVertex (taylorF)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces induces)
open TwistAuditTransfer (passRow)
open TwistChoiceCount (gammaExponent)
open TwistThetaCharacterAmplitudes (rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaEulerObservation (clock primitiveObservation correctionObservation retained_euler_observations)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaNativeLiteralTarget (prefix_error_at)
open TwistThetaOrdinaryPrefixMargin (prefixErrorDen literal_table_after_prefix)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator ordinateNumerator character_at_vertex)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaPrincipalEulerTarget (later)
open TwistThetaRightDirichletPrefix (dirichletPrefix)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (q o d t z Y C A D : PTm n) (B : ZT n) :=
  let U := uniformSchedule t z Y C
  let x := nativeData q o U.characterClock U.characterPrecision
  dirichletPrefix rawCharacterBody U.columns d x U.rowClock (phaseNumerator A D B) (phaseDenominator D)

theorem at_vertex (q o d W k z Y J H S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*W)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*W))
    (size : Γ ⊢[PRAAx] le d (pw (q*W) (two*k)))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*W)*(q*W)))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let h := factorHeight H
    let a := conductor q o
    let e := entry (table a d) (primitiveOrdinal q o)
    let X := q*W
    let p := value q o d (pw X k) z Y (X*X+num 3) (offsetNumerator S i)
      (targetDenominator S) (ordinateNumerator S H j)
    Γ ⊢[PRAAx] distanceBounded p (primitiveObservation q W h (a*d) (q*d) e J S H i j)
      one (prefixErrorDen q W h) := by
  intro h a e X p
  let A := offsetNumerator S i
  let D := targetDenominator S
  let B := ordinateNumerator S H j
  let data := ChangedLevelTaylorPrimeVertex.data (a*d) e J S H i j
  let corr := ChangedLevelTaylorQuotient.correctionData (a*d) (q*d) e S H i j
  let cost := multiplyModulus taylorF correctionF data corr
  let r := exponent cost (clock q W h)
  have hpos := Common.pos_of_one_le hq
  have packet := selected_induces q o hpos ho
  unfold induces at packet
  ipra_rcases packet as ⟨ha, divides, live, _⟩
  have apos := Common.pos_of_one_le ha
  have copA := coprime_dvd_left apos divides cop
  have hM := positive_product _ _ ha (le_trans Common.one_le_two hd.andE₁)
  have he := (twist_table_live a d (primitiveOrdinal q o) ha hd odd copA
    (lt_of_lt_of_le live (le_succ_self _))).andE₁
  ipra_rcases character_at_vertex (a*d) e J S H i j hM he hS left right hj hH as
    ⟨point, hD, _, _, inputs⟩
  have small := le_trans (dvd_le' apos divides hpos)
    (le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q hW))
  have approximation := prefix_error_at a (primitiveOrdinal q o) d X k z Y H A D J r B
    ha live hd odd copA small hX hk height size threshold hD (later q W h cost hq) inputs
  have move := congrAp2 taylorF (Prf.eqRefl r)
    (Common.congrPairT (.eqRefl (pairT (a*d) e)) (Common.congrPairT (.eqRefl J) point))
  have same : Γ ⊢[PRAAx] prefixErrorDen one X h ≐ prefixErrorDen q W h := by
    unfold prefixErrorDen X
    ipra_ring
  exact distance_congr (.eqRefl _) move (.eqRefl _) same approximation

theorem passing (q o d W k z Y J H S i j ks g m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*W)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*W))
    (size : Γ ⊢[PRAAx] le d (pw (q*W) (two*k)))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*W)*(q*W)))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W (factorHeight H))) (succ ks)) :
    let h := factorHeight H
    let X := q*W
    let p := value q o d (pw X k) z Y (X*X+num 3) (offsetNumerator S i)
      (targetDenominator S) (ordinateNumerator S H j)
    (Γ ⊢[PRAAx] lower g one (pw two (gammaExponent h))) →
    (Γ ⊢[PRAAx] bounded m (X*X+num 3) one) →
    (Γ ⊢[PRAAx] lower p one one ⋎ distanceBounded (qmul g (qmul p m)) (qmul g g) (num 16) (X*X)) →
    (Γ ⊢[PRAAx] passRow q d J ks (centeredVertex J S H i j) (marginAtWidth q W h) o) := by
  intro h X p gamma mollifier product
  let a := conductor q o
  let e := entry (table a d) (primitiveOrdinal q o)
  have near := at_vertex q o d W k z Y J H S i j hq hW ho hd odd cop hX hk height size
    threshold hS left right hj hH
  have factors := retained_euler_observations q d o W h J J S H i j ks hq hd odd cop ho hS left
    (le_trans right (by ipra_le!)) hj hH hH stage
  exact literal_table_after_prefix g p _ m (correctionObservation q W h (a*d) (q*d) e J S H i j) _
    q W h threshold gamma mollifier product near factors.andE₁ factors.andE₂

#print axioms passing
#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedEulerTarget
