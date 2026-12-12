import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAnchor

/-! Assemble the secant estimates over all augmented rows. The last
untwisted row uses the regularized principal series. Its partner remains
a nonprincipal character at the enlarged modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open CountedDiskPrincipalPoleCollar (polePoint)
open FarRightConcat (blockSumBody blockData root_sum_fold root_sum_append)
open FarRightPrincipalClosed (principalRoots)
open FarRightSums (rootsF levelData ordinals untwistedRoots twistedRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GeneratedExponentTables (count)
open KappaLinkCentre (twisted_block_value untwisted_block_value)
open KappaLinkCollar (marginIndex)
open KappaLinkSearch (sum_against_difference)
open PrimeRemainderCenterName (source)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open PrimeRemainderRealMeanRows (base base_principal parameters)
open PrimeRemainderRetainedRealLogDerivative (logDerivative)
open PrimeRemainderTaylorMeanRows (baseChart retainedChart row_at rowBody)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open RetainedTaylorEvaluationName (clock)
open RHContourAnchorRetained (collar cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def guards (q d J k u l v h r : PTm n) : Fm PTm n :=
  le (collar q J) (unit h) ⋏ le (collar (q*d) J) (unit h) ⋏ le (collarScale q J) (unit h) ⋏
  le (clock (marginIndex q J)) (succ k) ⋏ le (clock (marginIndex (q*d) J)) (succ k) ⋏
  le (clock (h+h)) (succ k) ⋏ le (succ k) l ⋏ le (two*(num 8*q)) (unit u) ⋏
  le (h+h+RHContourAnchorPrincipal.extra q J) u ⋏ le (reportStage q J u) v ⋏ le r h

def error (q d J : PTm n) :=
  count q*(cost (q*d) J+cost q J)+(cost (q*d) J+RHContourAnchorPrincipal.cost q J)

private theorem signs (x y : PTm n) :
    Γ ⊢[PRAAx] qsub x y ≐ qsub (qnegative y) (qnegative x) := by ipra_gauss_eq

private theorem twist (q d J k u l v h r i : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (g : Γ ⊢[PRAAx] guards q d J k u l v h r)
    (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    let b := unit h
    Γ ⊢[PRAAx] distanceBounded (logDerivative (q*d) (entry (table q d) i) J l (b+one) b)
      (inst2 (blockSumBody rootsF) i (blockData (table q d) (levelData (q*d) J k) (polePoint J)))
      (cost (q*d) J) (unit r) := by
  intro b
  unfold source at src
  unfold guards at g
  ipra_rcases src as ⟨hq,hd,ho,hc⟩
  ipra_rcases g as ⟨_,near,_,_,past,hk,hl,_,_,_,hr⟩
  have hqd := positive_product _ _ hq
    (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  exact distance_congr (.eqRefl _) (twisted_block_value q d J k _ i).eqSymm (.eqRefl _) (.eqRefl _)
    (RHContourAnchorRetained.against_roots _ _ _ _ _ _ _ hqd
      (twist_table_live q d i hq hd ho hc hi).andE₁ near past hk hl hr)

private theorem row (q d J k u l v h r i : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (g : Γ ⊢[PRAAx] guards q d J k u l v h r)
    (hi : Γ ⊢[PRAAx] lt i (count q)) :
    let b := unit h
    Γ ⊢[PRAAx] distanceBounded (inst2 rowBody i (parameters l v q d J b one))
      (qsub
        (inst2 (blockSumBody rootsF) i (blockData (table q d) (levelData (q*d) J k) (polePoint J)))
        (inst2 (blockSumBody rootsF) i (blockData (ordinals (count q)) (levelData q J k) (polePoint J))))
      (cost (q*d) J+cost q J) (unit r) := by
  intro b
  have twisted := twist q d J k u l v h r i src g (Order.lt_succ_of_le (le_of_lt hi))
  unfold guards at g
  ipra_rcases g as ⟨near,_,_,past,_,hk,hl,_,_,_,hr⟩
  have read : Γ ⊢[PRAAx] baseChart l v q i J b one ≐ retainedChart l q i J b one :=
    sel_zero (eqb_of_ne (Common.ne_of_lt hi))
  exact distance_congr
    ((signs _ _).eqTrans ((qsub_congr read.eqSymm (.eqRefl _)).eqTrans (row_at l v q d J b one i).eqSymm))
    (qsub_congr (.eqRefl _) (untwisted_block_value q J k _ i hi).eqSymm)
    (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ (unit_positive r) twisted
      (RHContourAnchorRetained.against_roots q i J k l h r src.andE₁ hi near past hk hl hr))

private theorem last (q d J k u l v h r : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (g : Γ ⊢[PRAAx] guards q d J k u l v h r) :
    let b := unit h
    let i := count q
    let R := principalRoots q J u
    Γ ⊢[PRAAx] distanceBounded (inst2 rowBody i (parameters l v q d J b one))
      (qsub
        (inst2 (blockSumBody rootsF) i (blockData (table q d) (levelData (q*d) J k) (polePoint J)))
        (rootSum R (length R) (polePoint J))) (cost (q*d) J+RHContourAnchorPrincipal.cost q J)
      (unit r) := by
  intro b i R
  have twisted := twist q d J k u l v h r i src g (Order.lt_succ_of_le (le_refl _))
  unfold guards at g
  ipra_rcases g as ⟨_,_,near,_,_,_,_,small,hu,hv,hr⟩
  have read : Γ ⊢[PRAAx] baseChart l v q i J b one ≐ base zero v q i J b one :=
    sel_one (eqb_of_eq (.eqRefl _))
  have principal := read.eqTrans (base_principal zero v q i J b one (.eqRefl _))
  exact distance_congr
    ((signs _ _).eqTrans ((qsub_congr principal.eqSymm (.eqRefl _)).eqTrans (row_at l v q d J b one i).eqSymm))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ (unit_positive r) twisted
      (RHContourAnchorPrincipal.against_roots q J u v h r src.andE₁ near small hu hv hr))

theorem total (q d J k u l v h r : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (g : Γ ⊢[PRAAx] guards q d J k u l v h r) :
    let R := append (untwistedRoots q J k) (principalRoots q J u)
    let S := twistedRoots q d J k
    let z := polePoint J
    Γ ⊢[PRAAx] distanceBounded (sum rowBody (succ (count q)) (parameters l v q d J (unit h) one))
      (qsub (rootSum S (length S) z) (rootSum R (length R) z)) (error q d J) (unit r) := by
  intro R S z
  have pos := unit_positive (Γ := Γ) r
  let A := blockSumBody rootsF
  refine distance_congr (GaussianRationalFiniteSum.sum_succ rowBody (count q) _).eqSymm
    (.eqTrans ?_ (qsub_congr
      ((root_sum_fold rootsF (table q d) (levelData (q*d) J k) z (succ (count q))).eqTrans
        (GaussianRationalFiniteSum.sum_succ A (count q) _)).eqSymm
      ((root_sum_append (untwistedRoots q J k) (principalRoots q J u) z).eqTrans
        (qadd_congr (root_sum_fold rootsF (ordinals (count q)) (levelData q J k) z (count q))
          (.eqRefl _))).eqSymm))
    (.eqRefl _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ pos
      (sum_against_difference rowBody A A (count q) (parameters l v q d J (unit h) one)
        (blockData (table q d) (levelData (q*d) J k) z)
        (blockData (ordinals (count q)) (levelData q J k) z)
        (cost (q*d) J+cost q J) (unit r) pos
        (fun i => row q d J k u l v h r i src.wk g.wk Prf.hyp0))
      (last q d J k u l v h r src g))
  ipra_gauss_eq

#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorSum
