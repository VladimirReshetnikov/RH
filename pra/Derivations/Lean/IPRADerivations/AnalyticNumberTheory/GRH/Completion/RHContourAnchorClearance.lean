import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists

/-! Static clearance at the point of regularization. Apply the local
margin of each individual table before concatenating the root lists.
In particular, the twisted principal slot uses the enlarged modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorClearance

open_ipra
open LeanProofs.IPRA.Analysis
open MarginFamilyApart (gap_of_room)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open FarRightSums (ownRoots twistedRoots rootsF levelData ordinals untwistedRoots
  twisted_block untwisted_block)
open FinePositionApart (fine_anchor fine_apart_denominator)
open FinePositionVertex (fine_vertex_bound fine_inner fit_fine_nonprincipal fit_fine_principal)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open KappaLinkCentre (pole_point_chart)
open KappaLinkCollar (marginIndex pole_scheduled)
open KappaLinkRootSums (floor_small stage_large)
open MarginFamilyCharacterMargin (cap_positive)
open MarginFamilyCharacters (charCap nonprincipal_centre_cap)
open MarginStepApart (nonprincipal_apart principal_apart)
open PrimeRemainderCenterName (source)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrincipalRawPoleSample (lower_weaken)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalAxisMargin (denominator denominator_positive)
open RetainedTaylorEvaluationName (clock)
open RHContourAnchorPayment (padding)
open RHContourMellinModel (regular)
open TubeMarksNodes (factorsApart)
open VerticalSchemaLists (apart_congr apart_mono apart_append blocksApart fold_apart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retained (q J : PTm n) := num 32*(num 16*charCap q J)*(num 8*denominator q)
def principal (q J : PTm n) := num 32*(num 16*charCap q J)*(num 8*q)
def separation (q d J : PTm n) := one+retained q J+principal q J+retained (q*d) J

ipra_subst RetainedLocalAxisMargin.denominator
  [RetainedEulerCenterReadback.stepDenFor,ite_true,NonrealEulerDirectShift.denominator,
    NonrealEulerCenterPayment.requiredDenominator,RetainedEulerCenterReadback.lipschitz,
    RetainedEulerCenterReadback.squareCap,RetainedTaylorValueLipschitz.cap,
    RetainedTaylorUniformValueBound.subst_cap,RetainedTaylorDegreeBudget.subst_magnitude,
    RetainedTaylorDegreeBudget.subst_outerNumerator]
ipra_subst KappaLinkCollar.marginIndex
  [PrimeRemainderRetainedLogDerivative.quotientCost,PrimeRemainderRetainedLogDerivative.floorDenominator,
    RetainedTaylorUniformDerivativeBound.subst_derivativeCap,GaussianRootSchedule.subst_binaryLength]
ipra_subst retained [MarginFamilyCharacters.subst_charCap]
ipra_subst CountedDiskPrincipalPoleCollar.polePoint [RetainedLocalEvaluatorAgreement.subst_centeredQuery]

private theorem position (J : PTm n) :
    Γ ⊢[PRAAx] bounded (polePoint J) (monus (num 16*anchor J) (num 7)) (num 16) :=
  bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
    (fine_vertex_bound J one one zero one zero (le_refl _) (by ipra_ring)
      (by ipra_le!) (zero_le _) (by ipra_le!))

theorem own (q o J k F : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hf : Γ ⊢[PRAAx] le (retained q J) F) :
    Γ ⊢[PRAAx] factorsApart (ownRoots q o J k) (polePoint J) one F := by
  let B := num 8*denominator q
  have hb : Γ ⊢[PRAAx] le one B := by ipra_pos [denominator_positive (Γ := Γ) q]
  have hc := cap_positive (Γ := Γ) q J
  have den := fine_apart_denominator (charCap q J) B hc hb
  have h := position (Γ := Γ) J
  have hq' := Common.pos_of_one_le hq
  exact apart_mono _ _ _ _ _ _ den.1 (le_trans den.1 hf) (mul_le_mul_left one hf)
    (nonprincipal_apart q o J k (polePoint J) (num 16) (charCap q J) one B one _
      hq' ho (RetainedHorizontalNonprincipalCenter.split_success _ _ _ _ hq ho (stage_large q J k hk))
      (center_admitted J).andE₁ (fine_anchor _ _ h) (by ipra_pos) den.1 hb den.2
      (nonprincipal_centre_cap _ _ _ _ _ _ _ hq' ho (by ipra_pos) (fine_inner _ _ h)
        (fit_fine_nonprincipal J))
      (pole_scheduled q o J (succ k) hq ho hk)
      (gap_of_room (num 16) _ _ one _ (by ipra_pos) hc hb
        (le_congr (.eqRefl _) (one_mul _).eqSymm (floor_small q J (succ k) hk))))

theorem split (q J k F : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) (unit k))
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit (succ (reportSplitStage q J (unit k)))))
    (hf : Γ ⊢[PRAAx] le (principal q J) F) :
    Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J (reportSplitStage q J (unit k)))
      (polePoint J) one F := by
  let B := num 8*q
  let C := charCap q J
  let R := monus (num 16*anchor J) (num 7)
  let S : PTm n := num 16*num 16
  let i := reportSplitStage q J (unit k)
  have hb : Γ ⊢[PRAAx] le one B := by ipra_pos
  have hc := cap_positive (Γ := Γ) q J
  have den := fine_apart_denominator C B hc hb
  have h := position (Γ := Γ) J
  have h' := bounded_radius_mono (polePoint J) R (num 16) (R*num 16) S
    (by ipra_pos) (by ipra_pos) (by ipra_le! using [S]) h
  exact apart_mono _ _ _ _ _ _ den.1 (le_trans den.1 hf) (mul_le_mul_left one hf)
    (principal_apart q J i (polePoint J) (num 16) C one B one _
      (CountedDiskPrincipalSplitCenter.report_split_success _ _ _ hq hL)
      (center_admitted J).andE₁ (fine_anchor _ _ h) (by ipra_pos) den.1 hb den.2
      (FloorFromMarginCaps.principal_centre_cap q J (succ i) (polePoint J) (R*num 16) S
        (num 16) (R*num 16+num 16) hq (by ipra_pos) (by ipra_pos) h' (by ipra_le! using [S])
        (fit_fine_principal J))
      (lower_weaken _ one B (num 3) B hb hb (by ipra_le!) (stored_pole_lower q J _ hq hL))
      (gap_of_room (num 16) _ _ one _ (by ipra_pos) hc hb (le_congr (.eqRefl _) (one_mul _).eqSymm small)))

theorem regular_rows (q J k F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hf : Γ ⊢[PRAAx] le (retained q J) F) :
    Γ ⊢[PRAAx] factorsApart (untwistedRoots q J k) (polePoint J) one F := by
  refine fold_apart rootsF (ordinals (count q)) (levelData q J k) (count q) _ _ _ ?_
  unfold blocksApart
  ipra_enter [ho] with [hq,hk,hf]
    using [GeneratedExponentTables.subst_count,MarginFamilyCharacters.subst_ordinals,
      FarRightSums.subst_levelData]
  exact apart_congr _ _ _ (untwisted_block _ _ _ (var 0) ho).eqSymm (own _ _ _ _ _ hq ho hk hf)

theorem twist_rows (q d J k F : PTm n)
    (src : Γ ⊢[PRAAx] source q d)
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex (q*d) J)) (succ k))
    (hf : Γ ⊢[PRAAx] le (retained (q*d) J) F) :
    Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) (polePoint J) one F := by
  refine fold_apart rootsF (table q d) (levelData (q*d) J k) (succ (count q)) _ _ _ ?_
  unfold blocksApart
  unfold source at src
  ipra_rcases src as ⟨hq,hd,ho,hc⟩
  have cop : Γ ⊢[PRAAx] SegmentPositivityTwisted.coprimeTo q d := hc
  ipra_enter [hi] with [hq,hd,ho,cop,hk,hf]
    using [GeneratedExponentTables.subst_count,FarRightSums.subst_levelData,
      AnalyticNumberTheory.Fermat.subst_prime,SegmentPositivityTwisted.subst_coprimeTo]
  have hqd := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  exact apart_congr _ _ _ (twisted_block _ _ _ _ (var 0)).eqSymm
    (own _ _ _ _ _ hqd (twist_table_live _ _ _ hq hd ho cop hi).andE₁ hk hf)

theorem at_one (q d J k F : PTm n)
    (src : Γ ⊢[PRAAx] source q d)
    (hk : Γ ⊢[PRAAx] le (padding q d J) k)
    (hf : Γ ⊢[PRAAx] le (separation q d J) F) :
    let x := chartOne (chartOrigin J)
    Γ ⊢[PRAAx] factorsApart (regular q J k (unit k)) x one F ⋏
      factorsApart (twistedRoots q d J k) x one F := by
  intro x
  have hp : Γ ⊢[PRAAx] le one k := by ipra_le! with [hk] using [padding]
  have hL := (RHContourListLengths.clock q J k src.andE₁ hp).andE₁
  have hs : Γ ⊢[PRAAx] le k (succ (reportSplitStage q J (unit k))) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (le_trans hp hL)) hL
  have hu : Γ ⊢[PRAAx] le (num 8) (unit k) :=
    le_trans (by ipra_le! with [hk] using [padding]) (RationalClosure.succ_le_two_pow k)
  have pay : Γ ⊢[PRAAx] le (binaryLength (two*(num 8*q))) k := by
    ipra_le! with [hk] using [padding]
  have paid := le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans pay hs))
  have r := apart_append _ _ _ _ _
    (regular_rows q J k F src.andE₁ (by ipra_le! with [hk] using [padding,RHContourRealAnchor.minimum])
      (by ipra_le! with [hf] using [separation]))
    (split q J k F src.andE₁ hu paid (by ipra_le! with [hf] using [separation]))
  have s := twist_rows q d J k F src (by ipra_le! with [hk] using [padding,RHContourRealAnchor.minimum])
    (le_trans (le_add_left _ _) hf)
  have changePoint := pole_point_chart (Γ := Γ) J
  exact .andI (by ipra_transport r with [changePoint]) (by ipra_transport s with [changePoint])

#print axioms at_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorClearance
