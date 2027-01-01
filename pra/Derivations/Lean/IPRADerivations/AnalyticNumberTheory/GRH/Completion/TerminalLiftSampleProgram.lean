import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagramProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftDiagrams
import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianObservationProgram
import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingRestrictedGrid

/-! # A single program for the rectangular samples

The common profile and scale come from the observation. A separate
program supplies the data allowed to vary with the two class labels
and the requested accuracy. The height, dimension, shifted selectors
and grid parameters are then determined. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open GaussianFillingAction (coordinateCount subst_coordinateCount)
open GaussianFillingBlocks (groups tag subst_groups)
open GaussianFillingExtension (embedded subst_embedded)
open GaussianFillingNode (restrictedBody restrictedParameters subst_restrictedParameters)
open GaussianGridMatrix (weightedSample subst_weightedSample mesh subst_mesh denominator
  subst_denominator span subst_span)
open GaussianRadialSplit (scale subst_scale)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalGainArchLiftDiagrams (laterColumns subst_laterColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def controls (k v b extra p xπ z : PTm n) :=
  pairT (pairT k (pairT v b)) (pairT (pairT extra p) (pairT xπ z))

def sample (G perm : PTm 2) (L D F d f W J Y m s k v b extra p xπ z : PTm n) :=
  let H := scale L
  let args := restrictedParameters D F d f W v b (denominator H J k extra xπ) L p
    (mesh H J k extra xπ) (span H J k extra xπ) Y s
  weightedSample (restrictedBody tag perm) G H J k extra xπ args z m s

def run (rows G perm : PTm 2) (j X y k v b extra p xπ z : PTm n) :=
  let f := count y
  let W := slots y
  let A := diagramAt rows (monus j one) j y
  let D := diagramAt rows j (succ j) y
  let F := groups f (rank (succ j) y)
  let B := sel (eqb j zero) zero (laterColumns (fstT (sndT (sndT y))))
  let Y := embedded A D f W B
  sample G perm (pw X (num 6)) D F (f*W) f W (coordinateCount F f) Y
    (retainedFillingCount D (f*W)) (width rows j y) k v b extra p xπ z

ipra_subst controls
ipra_subst sample {l}
ipra_subst run [sel,subst_ap2]

def applyControls (rows G perm : PTm 2) (j X y c : PTm n) :=
  let l := fstT c
  let r := sndT c
  run rows G perm j X y (fstT l) (fstT (sndT l)) (sndT (sndT l))
    (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r)) (sndT (sndT r))

ipra_subst applyControls

def jet (rows G perm choose : PTm 2) : PTm 2 :=
  applyControls rows G perm (fstT (var 0)) (inst1 readX (var 1))
    (inst1 readProfile (var 1)) (inst2 choose (var 0) (var 1))

theorem jet_at {rows G perm choose : PTm 2} {e x j X y k v b extra p xπ z : PTm n}
    (hj : Γ ⊢[PRAAx] fstT e ≐ j)
    (hx : Γ ⊢[PRAAx] inst1 readX x ≐ X)
    (hy : Γ ⊢[PRAAx] inst1 readProfile x ≐ y)
    (hc : Γ ⊢[PRAAx] inst2 choose e x ≐ controls k v b extra p xπ z) :
    Γ ⊢[PRAAx] inst2 (jet rows G perm choose) e x ≐ run rows G perm j X y k v b extra p xπ z := by
  refine Prf.eqTrans (t := applyControls rows G perm j X y (controls k v b extra p xπ z)) ?_ ?_
  · rw [jet,inst2,subst_applyControls]
    simp only [subst_fstT,subst_inst1,subst_inst2,Syn.subst_var,Matrix.cons_val]
    with_reducible ipra_congr (applyControls rows G perm (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hj,hx,hy,hc]
  · dsimp only [applyControls,controls]
    with_reducible ipra_pair_simp using [subst_run]

#print axioms subst_controls
#print axioms subst_sample
#print axioms subst_run
#print axioms subst_applyControls
#print axioms jet_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader
