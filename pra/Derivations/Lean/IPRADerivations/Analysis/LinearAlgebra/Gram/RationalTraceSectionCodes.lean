import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionMixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneSource
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportLevel

/-! # Read a section stored in a trace row

The program may choose a section by a case split. Equality of its
code with the computed matrix suffices to transfer the action and
the lift checks. The test and projection corrections use the graph
constraints, which are independent of the choice of section. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis

open_ipra
open PairedDiscriminants
open RationalGramFactors (subst_disc)
open RationalIntegralBlocks (subst_integerRect)
open RationalIntegralPlane (coordinates planeAction)
open RationalLevelColumns (subst_lifts)
open RationalMatrixAlgebra
open RationalMetricGraph (induced)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalPrimeValuation (subst_nonzero)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V W H J O j t τ T N f u X g h : PTm n}

theorem RationalIntegralPlane.liftBound_congr {R L d q b I M : PTm n}
    (eq : Γ ⊢[PRAAx] V ≐ W) (ok : Γ ⊢[PRAAx] liftBound R L H W d q b I M) :
    Γ ⊢[PRAAx] liftBound R L H V d q b I M := by
  dsimp only [liftBound]
  ipra_rw [eq] using [subst_integerRect,subst_matEq,subst_matMul,subst_ratInv,
    subst_disc,subst_magnitude,subst_nonzero,subst_denominatorOf]
  exact ok

namespace PairedDiscriminants

variable {z : FrameModel n} {l : TraceLift n} {x : CutData n}
variable {s : TracePair n} {c : TraceLift.Corrections n}

def FrameModel.sectionAction (z : FrameModel n) (g u h V : PTm n) :=
  let k := g*h
  let b := k+h
  let d := u*h
  let F := matMul (z.projected k h d) V b d b
  induced (z.reversed k h d) V (ratInv F b) b d

theorem FrameModel.sectionAction_congr (z : FrameModel n) (g u h : PTm n)
    (eq : Γ ⊢[PRAAx] V ≐ W) :
    Γ ⊢[PRAAx] z.sectionAction g u h V ≐ z.sectionAction g u h W := by
  dsimp only [sectionAction,induced]
  ipra_rw [eq] using [subst_matMul,subst_ratInv]

theorem FrameModel.sectionAction_plane {P : PTm n} (u V : PTm n)
    (chart : z.chart = coordinates P N g z.blocks h) :
    z.sectionAction g u h V = planeAction P N g z.blocks u h z.motion V := by
  unfold sectionAction projected reversed
  rw [chart]
  rfl

theorem TraceDiagram.onSection_plane {p : TraceProgram n} {P : PTm n}
    (l : TraceLift n) (X u V : PTm n)
    (chart : z.chart = coordinates P N p.g z.blocks h) :
    onSection l z V p.g X u h =
      p.planeGraph l P N z.blocks u h z.motion V (TraceProgram.generatorMap z X p.g u h l.m) := by
  unfold onSection FrameModel.constraints FrameModel.projected
  rw [chart]
  rfl

theorem TraceLift.graph_checks_congr {Q D L a b e d k p : PTm n}
    (eq : Γ ⊢[PRAAx] V ≐ W) :
    let y := fun B => l.graph Q D B (matMul D B k d k) L a b e d p
    (Γ ⊢[PRAAx] (y W).checks x s c H J O j t τ T N f) →
    (Γ ⊢[PRAAx] (y V).checks x s c H J O j t τ T N f) := by
  intro y ok
  dsimp only [checks,testRows,norm,projection,image,kernel,y,graph,volume] at ok ⊢
  ipra_rcases ok as ⟨norm,⟨ix,iz,src,test⟩,proj,vol,idx,clear⟩
  refine .andI norm (.andI (.andI ?_ (.andI ?_ (.andI ?_ test))) (.andI proj
    (.andI ?_ (.andI idx clear))))
  · ipra_rw [eq] using [subst_integerRect,subst_matMul]
    exact ix
  · ipra_rw [eq] using [subst_integerRect]
    exact iz
  · ipra_rw [eq] using [subst_lifts,subst_matMul]
    exact src
  refine .andI ?_ (.andI vol.andE₂.andE₁ ?_)
  · ipra_rw [eq] using [subst_matEq,subst_matMul,subst_ratInv]
    exact vol.andE₁
  ipra_rw [eq] using [subst_matMul,subst_magnitude,subst_denominatorOf,subst_disc]
  exact vol.andE₂.andE₂

#print axioms RationalIntegralPlane.liftBound_congr
#print axioms FrameModel.sectionAction_congr
#print axioms FrameModel.sectionAction_plane
#print axioms TraceDiagram.onSection_plane
#print axioms TraceLift.graph_checks_congr

end PairedDiscriminants
end LeanProofs.IPRA.Analysis
