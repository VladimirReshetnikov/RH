import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionIntersection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionApproximation

/-! Build both level projectors from generating tables. Mixed inner products and two expressions for the retained rows identify their intersection. Approximation by the generators suffices for the discarded energy. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap)
open SpreadInducedAction (coisometry)
open SpreadPacketAction (Levels)
open SpreadPacketProjection (generate generated_range generated_projection generated_columns
  intersection_gram range_projection range_columns mixed share_of_fit)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram adjoint)
open SpreadMatrixTrace (same chain flip pre post)
open SpreadTranslatedTable (translate)
open SpreadGramError (residual)
open SpreadLevelScale (share)

variable {Γ : List (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (L : Levels 1)

def levelSeed (A : PTm 1) :=
  let u := p.residue L
  generate residueRows A (succ u.j₀) u.K u.a.classes u.inner

def spans (A X : PTm 1) :=
  let M := (p.residue L).R
  same (adjoint p.Q p.a.columns M) (rightMap (p.levelKernel L A) X M M p.a.columns) M p.a.columns

def mixedTest (A B : PTm 1) :=
  let M := (p.residue L).R
  mixed (p.levelKernel L A) (p.levelKernel L B) (gram p.Q p.a.columns M) M

def fit (A W : PTm 1) :=
  let u := p.residue L
  share (residual (translate u.ambientPacket u.R u.d zero u.inner)
    (rightMap (p.levelKernel L A) W u.R u.R u.d) u.R u.d) u.R u.d

variable (f : Γ ⊢[PRAAx] L.valid) (hv : Γ ⊢[PRAAx] le one p.a.columns)
  (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns (p.residue L).R)
  (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns (p.residue L).R)

include f hv sq iso

theorem level_projection (A : PTm 1) :
    Γ ⊢[PRAAx] orthogonal (p.levelKernel L (p.levelSeed L A)) (p.residue L).R :=
  generated_projection residueRows residueDiff residueRecover A _ _ _ _ (Common.one_le_succ _)
    ((p.residue L).block_positive hv sq iso) (p.residue_laws L f) (p.residue_labels L f)

theorem level_fit (A W : PTm 1) (e : Γ ⊢[PRAAx] p.fit L A W) :
    Γ ⊢[PRAAx] p.initialShare L (p.levelSeed L A) :=
  share_of_fit _ _ _ W _ _ _ (p.level_projection L f hv sq iso A)
    (generated_columns residueRows residueDiff residueRecover A _ _ _ _ (Common.one_le_succ _)
      ((p.residue L).block_positive hv sq iso) (p.residue_laws L f) (p.residue_labels L f)) e

theorem level_intersection (A B X Y : PTm 1)
    (x : Γ ⊢[PRAAx] p.spans L A X) (y : Γ ⊢[PRAAx] p.spans L B Y)
    (h : Γ ⊢[PRAAx] p.mixedTest L A B) :
    let M := (p.residue L).R
    Γ ⊢[PRAAx] same (gram p.Q p.a.columns M)
      (rightMap (p.levelKernel L (p.levelSeed L A)) (p.levelKernel L (p.levelSeed L B)) M M M) M M := by
  intro M
  let u := p.residue L
  have eq (T : PTm 1) := generated_range residueRows residueDiff residueRecover T
    (succ u.j₀) u.K u.a.classes u.inner (Common.one_le_succ _)
    (u.block_positive hv sq iso) (p.residue_laws L f) (p.residue_labels L f)
  have a (T : PTm 1) := range_projection (Γ := Γ) residueRows T (succ u.j₀) u.K u.a.classes u.inner
  have b (T : PTm 1) := range_columns (Γ := Γ) residueRows T (succ u.j₀) u.K u.a.classes u.inner
  exact chain (intersection_gram _ _ _ X Y M _ (a A) (a B) (b A) (b B) iso x y h)
    (flip (chain (post _ M (eq A)) (pre _ M (eq B))))

#print axioms level_projection
#print axioms level_fit
#print axioms level_intersection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
