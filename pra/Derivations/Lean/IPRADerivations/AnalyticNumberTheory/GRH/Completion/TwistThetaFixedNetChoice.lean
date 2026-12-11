import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFixedMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEulerSchedule
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SpecializeTactic

/-! Certify one fixed table net from a local margin at each detector width.
The prime-supply budget fixes the range before the test is assembled. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFixedNetChoice

open_ipra
open LeanProofs.IPRA.Analysis
open TwistAuditCertificate (passNet subst_passNet failureTest failure_test_accepts pass_net_margin_mono)
open TwistChoiceSelection (parameters candidateBit chosen)
open TwistThetaExcludedMask (acceptsUpTo)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth margin_positive shell_margin_le)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaWidthAnnulus (widthAt primeCutoff subst_widthAt subst_primeCutoff)
open TwistThetaWidthChoice (acceptsOnWidths)
open TwistThetaEulerSchedule (choose_of_euler_supply eulerSupply finalCutoff finalWidth shellCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def netData (J ks points B : PTm n) : PTm n :=
  pairT (pairT J ks) (pairT points B)

ipra_subst netData

private def stageField : PTm 1 := fstT (fstT (var 0))
private def clockField : PTm 1 := sndT (fstT (var 0))
private def pointsField : PTm 1 := fstT (sndT (var 0))
private def marginField : PTm 1 := sndT (sndT (var 0))

abbrev netTest := failureTest stageField clockField pointsField marginField

theorem net_test_at (d q a J ks points B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (inst2 netTest d (parameters q a (netData J ks points B)) ≐ zero)
      (passNet q d J ks points B) := by
  let X := parameters q a (netData J ks points B)
  let data := sndT (sndT X)
  have hq : Γ ⊢[PRAAx] fstT X ≐ q := fst_pair _ _
  have fields : Γ ⊢[PRAAx] (inst1 stageField data ≐ J) ⋏ (inst1 clockField data ≐ ks) ⋏
      (inst1 pointsField data ≐ points) ⋏ (inst1 marginField data ≐ B) := by
    ipra_split!
    all_goals
      simp only [stageField, clockField, pointsField, marginField, inst1, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero]
      ipra_pair_simp using [data, X, parameters, netData]
  ipra_rcases fields as ⟨hJ, hks, hpoints, hB⟩
  have read := failure_test_accepts (Γ := Γ) stageField clockField pointsField marginField d X
  refine .iffI ?_ ?_
  · ipra_enter [passes] with [read, hq, hJ, hks, hpoints, hB]
    ipra_eqSubsts (passNet (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
      with [hq, .eqRefl d, hJ, hks, hpoints, hB] from (read.iffMp passes)
  · ipra_enter [rows] with [read, hq, hJ, hks, hpoints, hB]
    apply read.iffMpr
    ipra_eqSubsts (passNet (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
      with [hq.eqSymm, .eqRefl d, hJ.eqSymm, hks.eqSymm, hpoints.eqSymm, hB.eqSymm] from rows

/-- An unmarked candidate verifies all stored points at its local margin. -/
def localNetUpTo (q D y J ks points B : PTm n) : Fm PTm n := .all
  (le (var 0) (Syn.shift D) ⟶
    (candidateBit (var 0) (Syn.shift y) ≐ one) ⟶
    (inst2 selector (var 0) (Syn.shift y) ≐ zero) ⟶
    passNet (Syn.shift q) (var 0) (Syn.shift J) (Syn.shift ks) (Syn.shift points) (Syn.shift B))

ipra_subst localNetUpTo [Syn.subst_shift, Syn.shift_subst, subst_passNet]

theorem accept_fixed_net_up_to (q a D y J ks points B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hBC : Γ ⊢[PRAAx] le B C)
    (localPass : Γ ⊢[PRAAx] localNetUpTo q D y J ks points B) :
    Γ ⊢[PRAAx] acceptsUpTo netTest selector D (parameters q a (netData J ks points C)) y := by
  unfold acceptsUpTo
  ipra_enter [hD, candidate, unmarked] with [hB, hBC, localPass] using [subst_localNetUpTo]
  ipra_scope d sh _
  ipra_specialize localPass at d as rows with [hD, candidate, unmarked]
    using [localNetUpTo, subst_passNet, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  have weakened := pass_net_margin_mono (sh q) d (sh J) (sh ks) (sh points) (sh B) (sh C) hB hBC rows
  exact (net_test_at d (sh q) (sh a) (sh J) (sh ks) (sh points) (sh C)).iffMpr weakened

/-- The local test margins vary with the widths. The chart, stage and
net data are chosen once for the largest width. -/
def localNets (q a k W H h J ks points s p z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶
    let V := widthAt (Syn.shift W) (succ (var 0))
    let y := parameters (Syn.shift q) (Syn.shift a)
      (selectorData (Syn.shift q) (Syn.shift k) V (Syn.shift s) (Syn.shift p) (Syn.shift z))
    localNetUpTo (Syn.shift q) (primeCutoff (Syn.shift q) (Syn.shift k) V) y
      (Syn.shift J) (Syn.shift ks) (Syn.shift points) (marginAtWidth (Syn.shift q) V (Syn.shift h)))

theorem accepts_of_local_nets (q a k W H h J ks points s p z : PTm n)
    (localPass : Γ ⊢[PRAAx] localNets q a k W H h J ks points s p z) :
    let C := marginAtWidth q (widthAt W H) h
    Γ ⊢[PRAAx] acceptsOnWidths netTest q a k W H (netData J ks points C) s p z := by
  intro C
  unfold acceptsOnWidths
  ipra_enter [hj] with [localPass] using [C, subst_marginAtWidth, subst_widthAt]
  ipra_scope i sh _ shifting [q, a, k, h, W]
  let V := widthAt W' (succ i)
  let D := primeCutoff q' k' V
  let y := parameters q' a' (selectorData q' k' V (sh s) (sh p) (sh z))
  ipra_specialize localPass at i as rows with [hj]
    using [localNets, subst_localNetUpTo, subst_widthAt, subst_primeCutoff, subst_marginAtWidth,
      Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact accept_fixed_net_up_to q' a' D y (sh J) (sh ks) (sh points)
    (marginAtWidth q' V h') (marginAtWidth q' (widthAt W' (sh H)) h')
    (margin_positive q' V h') (shell_margin_le q' W' h' i (sh H) hj) rows

theorem choose_fixed_net (q a k W Z h J ks points s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (localPass : Γ ⊢[PRAAx] localNets q a k W (shellCount Z) h J ks points s p z)
    (supply : Γ ⊢[PRAAx] eulerSupply q a k W Z) :
    let C := marginAtWidth q (finalWidth W Z) h
    let D := finalCutoff q k W Z
    let X := parameters q a (netData J ks points C)
    let d := chosen netTest D X
    Γ ⊢[PRAAx] le d D ⋏ (candidateBit d X ≐ one) ⋏ passNet q d J ks points C := by
  intro C D X d
  have chosenNet := choose_of_euler_supply netTest q a k W Z (netData J ks points C) s p z pᵣ
    hq hW hk supply (accepts_of_local_nets q a k W (shellCount Z) h J ks points s p z localPass)
  ipra_rcases chosenNet as ⟨inRange, candidate, passes⟩
  exact .andI inRange (.andI candidate ((net_test_at d q a J ks points C).iffMp passes))

#print axioms net_test_at
#print axioms accepts_of_local_nets
#print axioms choose_fixed_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFixedNetChoice
