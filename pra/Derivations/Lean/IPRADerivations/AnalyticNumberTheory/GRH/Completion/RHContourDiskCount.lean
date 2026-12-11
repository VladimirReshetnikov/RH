import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedVertexCapCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUniformBoundary

/-! A stage-independent bound on root occurrences in disks of radius
7/4 about the column Re = 2. The radius is 14/15 of the chart radius.
Use the actual reflected polynomial of each returned factorization. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (count_of_center_with_reserve rootRadii)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer remainder_factorization)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskNormalizedRootPartition (selected)
open CountedDiskPrincipalNormalizedRoots (normalizedRoots)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_readback vertex_query_center)
open CountedDiskUnitCenteredMean (center_upper)
open CountedGridResolutionTerm (majorantT)
open FarRightSums (ownRoots)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianTaylorSplitCore (root_count returned_status)
open GeneratedExponentTables (count)
open JoinNoGoOrder (lower_mono)
open PrincipalTaylorSplit (source)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedVertexCapPoint (vertexBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (J j : PTm n) := vertexCenter J one (J+num 8) j
def disk (R c : PTm n) := length (selected (normalizedRoots R (length R) c))
def rate (M : PTm n) := num 11 * (num 36 + binaryLength (two*M))

ipra_subst point
ipra_subst disk
ipra_subst rate

theorem after_factoring (R c N U C f M : PTm n) (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hc : Γ ⊢[PRAAx] length C ≐ succ U)
    (hf : Γ ⊢[PRAAx] lower f one (num 8)) :
    let W := selected (normalizedRoots R N c)
    (Γ ⊢[PRAAx] rootRadii W (length W)) →
    (Γ ⊢[PRAAx] f ≐ qmul (evaluate C qzero) (linearProduct W (length W) qzero)) →
    (Γ ⊢[PRAAx] unitCircleCap (remainderBuffer C W U (length W)) M) →
    (Γ ⊢[PRAAx] le (disk R c) (rate M)) := by
  intro W roots fact cap
  let G := remainderBuffer C W U (length W)
  have read := remainder_factorization C W U (length W) f qzero hc
    (GaussianMonicResidualRadius.zero_bounded _ _ (le_refl one)) roots fact
  have top := center_upper G (U+length W) M (GaussianRationalPolynomialProduct.product_length _ _ _ _) cap
  have e : Γ ⊢[PRAAx] disk R c ≐ length W := by
    dsimp only [disk,W]
    ipra_congr (length (selected (normalizedRoots (var 0) (var 1) (var 2))) : PTm 3)
      with [.eqRefl R,hN,.eqRefl c]
  exact le_congr e.eqSymm (.eqRefl _) (count_of_center_with_reserve W (length W) f (evaluate G qzero)
    M (num 36+binaryLength (two*M)) roots read
    (lower_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos) hf (by ipra_le!)) top
    (le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp Common.one_le_two (le_add_left _ _)))
    (le_add_right _ _))

open RetainedCountedMarginReference in
theorem nonprincipal (q b J k j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] lt b (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hj : Γ ⊢[PRAAx] le j (two*(J+num 8))) :
    Γ ⊢[PRAAx] le (disk (ownRoots q b J k) (point J j)) (rate (one+vertexBudget q (J+num 8))) := by
  let H := J+num 8
  let c := point J j
  let M := vertexBudget q H
  have split := RetainedHorizontalNonprincipalCenter.split_success q b J k hq hb hk
  have h := root_count (splitSource q b J k) (horizon q J (succ k)) (splitStage q J k)
    (core_status q b J k split)
  have hj' : Γ ⊢[PRAAx] le j (two*(H*one)) := by ipra_le! with [hj] using [H]
  have src := RetainedVertexCapCircle.source_circle_cap q b J k one H j M hq hb hk
    (le_refl _) (le_refl _) hj' (le_refl _)
  exact after_factoring _ c (splitDegree q b J k) (length (outwardRoots q b J k c))
    (outside q b J k c) _ _ h (outside_length _ _ _ _ _)
    (reference_center_lower q b J k one H j hq hb (le_refl _) (by ipra_le! with [hj] using [H]) (le_refl _) hk split)
    (selected_root_radii _ _ _ _ _) (selected_factorization _ _ _ _ _ _ split)
    (RetainedCountedMarginBoundary.circle_cap_of_source q b J k one H j (one+M) M hq hb hk
      (le_refl _) (le_refl _) hj' (le_refl _) src)

open CountedDiskPrincipalSplitChart CountedDiskPrincipalSelectedFactors in
theorem regularized (q J L j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hj : Γ ⊢[PRAAx] le j (two*(J+num 8))) :
    Γ ⊢[PRAAx] le (disk (principalRoots q J L) (point J j)) (rate (majorantT q (J+num 8))) := by
  let H := J+num 8
  let c := point J j
  let t := reportSplitStage q J L
  let P := reference q J t c
  have split := report_split_success q J L hq hL
  have h := root_count (source q J (succ t)) (horizon q J (succ t)) (splitStage q J t)
    ((returned_status _ _ _).eqSymm.eqTrans split)
  have at_center := (evaluate_congr (.eqRefl P) (vertex_query_center one (le_refl one))).eqSymm.eqTrans
    ((reference_value q J t c (vertexQuery one (two*one)) split).eqTrans
      (evaluate_congr (.eqRefl _) (vertex_query_readback J one H (two*one) j (le_refl _))))
  have low := PrincipalRightStripSplitMargin.split_lower q J L one H (two*one) j
    hq hL (le_refl _) (le_refl _) (by ipra_le!) (by ipra_le! with [hj] using [H]) (le_refl _)
  exact after_factoring _ c (splitDegree q J t) (length (outwardRoots q J t c))
    (outsidePolynomial q J t c) _ _ h (outside_length _ _ _ _)
    (lower_congr at_center.eqSymm (.eqRefl _) (.eqRefl _) low)
    (selected_root_radii _ _ _ _) (selected_factorization _ _ _ _ _ split)
    (CountedDiskPrincipalUniformBoundary.circle_cap q J L one j hq hL (le_refl _) (by ipra_le! with [hj]))

#print axioms after_factoring
#print axioms nonprincipal
#print axioms regularized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskCount
