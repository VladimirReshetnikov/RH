import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAugmentedMargin
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! Point addresses and primitive bounds on a stored mesh give the
actual passNet certificate used by the candidate selector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAugmentedNet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditCertificate (passNet)
open TwistAuditTransfer (passRows subst_passRows)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters candidateBit)
open TwistThetaAugmentedMargin (primitiveRows passing_rows)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaTableMargin (tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The address programs read the report coordinates of a stored
point. The gamma and mollifier row programs also receive its index. -/
def primitiveNet (re im g m : PTm 2) (q d W h J K S H points x : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let a := inst2 re i (sh x)
  let b := inst2 im i (sh x)
  .all (lt i (length (sh points)) ⟶
    (entry (sh points) i ≐ centeredVertex (sh K) (sh S) (sh H) a b) ⋏
      le (sh S) (two*a) ⋏ le a (num 4*sh S) ⋏ le b (two*(sh S*sh H)) ⋏
      primitiveRows g m (sh q) (sh d) (sh W) (sh h) (sh J) (sh S) (sh H) a b (pairT i (sh x)))

private theorem point_congr (q d J ks B : PTm n) {z w : PTm n}
    (e : Γ ⊢[PRAAx] z ≐ w) (h : Γ ⊢[PRAAx] passRows q d J ks z B) :
    Γ ⊢[PRAAx] passRows q d J ks w B := by
  let t := passRows (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift ks) (var 0) (Syn.shift B)
  have replace := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) t (Syn.inst z) (Syn.inst w)
    (fun j => Fin.cases e (fun i => .eqRefl (var i)) j)
  simpa only [t, subst_passRows, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    replace (by simpa only [t, subst_passRows, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h)

/-- The original finite detector accepts the candidate throughout a
stored net with native primitive margin estimates at its addresses. -/
theorem passing_net (re im g m : PTm 2) (q a d y W h J K S H ks points x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (candidate : Γ ⊢[PRAAx] candidateBit d (parameters q a y) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S)
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W h)) (succ ks))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W)))
    (estimates : Γ ⊢[PRAAx] primitiveNet re im g m q d W h J K S H points x) :
    Γ ⊢[PRAAx] passNet q d K ks points (marginAtWidth q W h) := by
  unfold passNet
  unfold primitiveNet at estimates
  ipra_enter [hi] with [hq, candidate, hS, hJ, hK, stage, threshold]
    using [subst_length, subst_marginAtWidth, RetainedTaylorEvaluationName.subst_clock,
      clock, tableErrorDen, GaussianRootSchedule.subst_binaryLength, gammaExponent,
      PTm.subst_num, subst_ap2]
  ipra_scope i sh _ shifting [q, a, d, y, W, h, J, K, S, H, ks, points, x]
  let u := inst2 re i x'
  let v := inst2 im i x'
  ipra_rcases (estimates.allOpen.wk.impE hi) as ⟨point, realPart, hr, hj, rows⟩
  exact point_congr q' d' K' ks' (marginAtWidth q' W' h') point.eqSymm
    (passing_rows g m q' a' d' y' W' h' J' K' S' H' u v ks' (pairT i x')
      hq candidate hS realPart hr hj hJ hK stage threshold rows)

#print axioms passing_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAugmentedNet
