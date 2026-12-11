import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAugmentedNet
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFixedNetChoice
import IPRADerivations.Core.BinderTactics

/-! Feed the primitive estimates for the original unmarked candidates
and upper widths into the exact local-net premise of the selector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLocalPrimitiveReports

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootScheduleOrder (binary_length_mono)
open TwistChoiceCount (gammaExponent width)
open TwistChoiceSelection (parameters candidateBit)
open TwistThetaAugmentedNet (primitiveNet passing_net)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaFixedNetChoice (localNetUpTo localNets)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaTableMargin (tableErrorDen shell_threshold_with_reserve)
open TwistThetaWidthAnnulus (primeCutoff widthAt subst_widthAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Only actual candidate primes that survive the selector need
primitive estimates. At each such candidate the point estimates cover
all augmented ordinals. -/
def candidateReports (re im g m : PTm 2) (q a D y W h J K S T points x : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let d : PTm (n+1) := var 0
  let y' := parameters (sh q) (sh a) (sh y)
  .all (le d (sh D) ⟶ (candidateBit d y' ≐ one) ⟶ (inst2 selector d y' ≐ zero) ⟶
    primitiveNet re im g m (sh q) d (sh W) (sh h) (sh J) (sh K) (sh S) (sh T) (sh points) (pairT d (sh x)))

/-- The primitive reports use the actual width schedule, candidate
cutoff, and selector data. The primitive sample programs receive the
original width along with the candidate and point indices. -/
def shellReports (re im g m : PTm 2)
    (q a k W H h J K S T points s p z x : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let V := widthAt (sh W) (succ i)
  let y := selectorData (sh q) (sh k) V (sh s) (sh p) (sh z)
  .all (lt i (sh H) ⟶ candidateReports re im g m (sh q) (sh a)
    (primeCutoff (sh q) (sh k) V) y V (sh h) (sh J) (sh K) (sh S) (sh T) (sh points) (pairT V (sh x)))

private theorem candidate_pass (re im g m : PTm 2) (q a D y W h J K S T ks points x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hJ : Γ ⊢[PRAAx] le T (J+num 8)) (hK : Γ ⊢[PRAAx] le T (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W)))
    (reports : Γ ⊢[PRAAx] candidateReports re im g m q a D y W h J K S T points x) :
    Γ ⊢[PRAAx] localNetUpTo q D (parameters q a y) K ks points (marginAtWidth q W h) := by
  unfold localNetUpTo
  unfold candidateReports at reports
  ipra_enter [hD, candidate, unmarked] with [hq, hS, hJ, hK, stage, threshold]
    using [subst_marginAtWidth, RetainedTaylorEvaluationName.subst_clock,
      clock, tableErrorDen, GaussianRootSchedule.subst_binaryLength, gammaExponent, PTm.subst_num, subst_ap2]
  ipra_scope d sh _ shifting [q, a, D, y, W, h, J, K, S, T, ks, points, x]
  have input := ((reports.allOpen.wk.wk.wk.impE hD).impE candidate).impE unmarked
  exact passing_net re im g m q' a' d y' W' h' J' K' S' T' ks' points' (pairT d x')
    hq candidate hS hJ hK stage threshold input

theorem stage_width_mono (q V W h : PTm n) (hVW : Γ ⊢[PRAAx] le V W) :
    Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V h))
      (RetainedTaylorEvaluationName.clock (clock q W h)) := by
  have linear := mul_le_mul_left q hVW
  have square := Common.mul_le_mul linear linear
  have h := mul_le_mul_right (pw two (two*q))
    (mul_le_mul_left (num 4*pw two (gammaExponent h)) (add_le_add_right (num 3) square))
  unfold RetainedTaylorEvaluationName.clock clock
  exact add_le_add_right (num 543) (add_le_add_left (num 26) (binary_length_mono (mul_le_mul_left (num 3) h)))

/-- The original selector's local-net premise follows from the
primitive reports at precisely its original unmarked candidates. -/
theorem local_nets_from_reports (re im g m : PTm 2)
    (q a k W H h J K S T ks points s p z x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le (width q k h) W) (hS : Γ ⊢[PRAAx] le one S)
    (hJ : Γ ⊢[PRAAx] le T (J+num 8)) (hK : Γ ⊢[PRAAx] le T (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q (widthAt W H) h)) (succ ks))
    (reports : Γ ⊢[PRAAx] shellReports re im g m q a k W H h J K S T points s p z x) :
    Γ ⊢[PRAAx] localNets q a k W H h K ks points s p z := by
  unfold localNets
  unfold shellReports at reports
  ipra_enter [hi] with [hq, hW, hS, hJ, hK, stage]
    using [width, gammaExponent, TwistChoiceCount.widthExponent, TwistChoiceCount.slack,
      RetainedTaylorEvaluationName.subst_clock, clock, tableErrorDen, subst_widthAt,
      GaussianRootSchedule.subst_binaryLength, PTm.subst_num, subst_ap2]
  ipra_scope i sh _ shifting [q, a, k, W, H, h, J, K, S, T, ks, points, s, p, z, x]
  let V := widthAt W' (succ i)
  let y := selectorData q' k' V s' p' z'
  have widthLe : lt i H' :: Γ.map Fm.shift ⊢[PRAAx] le V (widthAt W' H') := by
    unfold V widthAt
    exact mul_le_mul_left W' (pw_le_pw_exp Common.one_le_two hi)
  have stageAt := le_trans (stage_width_mono q' V (widthAt W' H') h' widthLe) stage
  have data := reports.allOpen.wk.impE hi
  exact candidate_pass re im g m q' a' (primeCutoff q' k' V) y V h' J' K' S' T' ks' points' (pairT V x')
    hq hS hJ hK stageAt (shell_threshold_with_reserve q' k' h' W' i hq hW) data

#print axioms stage_width_mono
#print axioms local_nets_from_reports

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLocalPrimitiveReports
