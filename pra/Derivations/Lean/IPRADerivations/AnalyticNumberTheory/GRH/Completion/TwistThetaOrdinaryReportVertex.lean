import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLiteralTargetMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreValidity
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorPrimeVertex

/-! Match the original report vertex, the literal strip target, and
the native full-report Taylor evaluator on the same rational query. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate displacement ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open TwistThetaOrdinaryDirichletClockTransfer (characterInputs character_inputs_of_report evaluatorInputs)
open TwistThetaOrdinaryDirichletPayment (square_le_reflect)
open TwistThetaStripMollifierVertex (phaseDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offsetNumerator (S i : PTm n) : PTm n := monus (two*i) S

def targetDenominator (S : PTm n) : PTm n := two*S

def ordinateNumerator (S H j : PTm n) : ZT n := ⟨two*j,two*(S*H)⟩

/-- At a report vertex in the strip, the displayed coordinate and native
Taylor source agree with the exact doubled-denominator strip target. -/
theorem character_at_vertex (d o J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one d) (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count d))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let A := offsetNumerator S i
    let D := targetDenominator S
    let B := ordinateNumerator S H j
    let b := phaseDenominator D
    let a := D+two*A
    Γ ⊢[PRAAx] (centeredQuery J a b B.pos B.neg D ≐ centeredVertex J S H i j) ⋏
      le one D ⋏ le (two*A) (num 3*D) ⋏ le (zabs B) (H*D) ⋏
      characterInputs d o J a b B.pos B.neg D H := by
  intro A D B b a
  have hD : Γ ⊢[PRAAx] le one D := positive_product two S Common.one_le_two hS
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [hD] using [b,phaseDenominator]
  have e : Γ ⊢[PRAAx] S+A ≐ two*i := (eq_add_of_le left).eqSymm
  have hA : Γ ⊢[PRAAx] le (two*A) (num 3*D) := by
    have relation := natEq e
    ipra_le 4*sl right using
      dsimp only [D,targetDenominator]
      ipra_simps
      linear_combination -2*relation
  have hB : Γ ⊢[PRAAx] le (zabs B) (H*D) := by
    apply square_le_reflect
    have interval := mul_le_mul_right j hj
    have norm := zabs_sq (Γ := Γ) B
    ipra_simps
    ipra_le 4*sl interval using
      rw [norm]
      dsimp only [D,B,targetDenominator,ordinateNumerator]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have chart : Γ ⊢[PRAAx] centeredQuery J a b B.pos B.neg D ≐ centeredQuery J i S j (S*H) S := by
    ipra_gauss_eq with [hS,hD,hb,e] using [a,b,B,D,targetDenominator,ordinateNumerator,phaseDenominator,
      centeredQuery,displacement,coordinate,ordinate,weightCoordinate,ComplexPhase.numerator,
      GaussianDominantPairAlgebra.radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]
  have point := chart.eqTrans (query_eq_vertex J S H i j hS)
  have lo : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans left (mul_le_mul_right i (by ipra_le!))
  have hi : Γ ⊢[PRAAx] le i (num 4*S) :=
    le_trans right (mul_le_mul_right S (by ipra_le!))
  have source := ChangedLevelTaylorPrimeVertex.taylor_source_at_vertex d o J S H i j hq ho hS lo hi hj hH
  have disk := bound_congr point.eqSymm (.eqRefl _) (.eqRefl _) source.andE₂.andE₂.andE₂
  have sameOrdinate : Γ ⊢[PRAAx] ComplexPhase.coefficient j (S*H) S ≐
      ComplexPhase.coefficient B.pos B.neg D := by
    ipra_gauss_eq with [hS,hD] using [B,D,targetDenominator,ordinateNumerator,ComplexPhase.coefficient,ComplexPhase.numerator]
  have ord := bound_congr sameOrdinate (.eqRefl _) (.eqRefl _) (vertex_ordinate_bound S H j hS hj)
  have halfPlane : Γ ⊢[PRAAx] le b (two*a) :=
    le_of_eq_add (d := num 4*A) (by dsimp only [a,b,phaseDenominator]; ipra_ring)
  have strided : Γ ⊢[PRAAx] le b ((two*num 16)*a) :=
    le_trans halfPlane (mul_le_mul_right a (by ipra_le!))
  have report : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source d o J a b B.pos B.neg D H :=
    .andI (.andI hq (.andI ho (.andI hb (.andI strided (.andI hD (.andI ord (by ipra_pos))))))) disk
  exact .andI point (.andI hD (.andI hA (.andI hB (character_inputs_of_report d o J a b B.pos B.neg D H halfPlane report))))

theorem evaluator_at_vertex (d J S H i j : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let A := offsetNumerator S i
    let D := targetDenominator S
    let B := ordinateNumerator S H j
    let b := phaseDenominator D
    let a := D+two*A
    Γ ⊢[PRAAx] (centeredQuery J a b B.pos B.neg D ≐ centeredVertex J S H i j) ⋏
      le one D ⋏ le (two*A) (num 3*D) ⋏ le (zabs B) (H*D) ⋏
      evaluatorInputs (succ d) J a b B.pos B.neg D H :=
  character_at_vertex (succ d) (indexOfRaw (succ d) (legendreRaw (succ d))) J S H i j
    (Common.one_le_succ d) (legendre_index_live (succ d) prime odd).andE₁ hS left right hj hH

#print axioms character_at_vertex
#print axioms evaluator_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportVertex
