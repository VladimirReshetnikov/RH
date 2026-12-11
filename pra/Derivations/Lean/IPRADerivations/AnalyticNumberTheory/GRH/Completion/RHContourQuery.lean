import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortCompare

/-! Encode an external parameter and two bound vertex indices as one
input. All grid clocks and arithmetic source fields read only the first
coordinate. Only the spectral program reads the vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQuery

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderHarmonicBound (SmoothingData)
open RHContourShortCompare (spectralPoint)
open RHContourShortGrid (grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPoint (x a j : PTm n) := pairT x (pairT a j)
def base (x : PTm n) := atPoint x zero zero
def lift (F : PTm 1) := scalarAt F (fstT (var 0 : PTm 1))
def column : PTm 1 := fstT (sndT (var 0))
def row : PTm 1 := sndT (sndT (var 0))
def fixed (q d b r extra : PTm 1) := grid (lift q) (lift d) (lift b) (lift r) (lift extra)
def argument (b : PTm 1) := spectralPoint column (lift b) row

ipra_subst atPoint
ipra_subst base

theorem lifted (F : PTm 1) (x a j : PTm n) :
    Γ ⊢[PRAAx] scalarAt (lift F) (atPoint x a j) ≐ scalarAt F x := by
  simp only [lift,scalarAt,Syn.subst_subst,subst_fstT,Syn.subst_var]
  exact Prf.eqCongr F (fun _ => fst_pair _ _)

theorem column_at (x a j : PTm n) : Γ ⊢[PRAAx] scalarAt column (atPoint x a j) ≐ a := by
  simp only [column,atPoint,scalarAt,subst_fstT,subst_sndT,Syn.subst_var]
  ipra_rw [snd_pair,fst_pair]

theorem row_at (x a j : PTm n) : Γ ⊢[PRAAx] scalarAt row (atPoint x a j) ≐ j := by
  simp only [row,atPoint,scalarAt,subst_sndT,Syn.subst_var]
  ipra_rw [snd_pair,snd_pair]

theorem argument_at (b : PTm 1) (x a j : PTm n) :
    Γ ⊢[PRAAx] scalarAt (argument b) (atPoint x a j) ≐ spectralPoint a (scalarAt b x) j := by
  have read : scalarAt (argument b) (atPoint x a j) =
      spectralPoint (scalarAt column (atPoint x a j)) (scalarAt (lift b) (atPoint x a j))
        (scalarAt row (atPoint x a j)) := RHContourShortCompare.subst_spectralPoint _ _ _ _
  rw [read]
  ipra_rw [column_at, lifted, row_at]

def sameSource (s : SmoothingData) (x y : PTm n) : Fm PTm n :=
  scalarAt s.twist x ≐ scalarAt s.twist y ⋏ scalarAt s.modulus x ≐ scalarAt s.modulus y ⋏
  scalarAt s.cutoff x ≐ scalarAt s.cutoff y ⋏ scalarAt s.mesh x ≐ scalarAt s.mesh y ⋏
  scalarAt s.horizon x ≐ scalarAt s.horizon y

def same (g : Grid) (x y : PTm n) : Fm PTm n :=
  sameSource g.source x y ⋏ scalarAt g.offset x ≐ scalarAt g.offset y ⋏
  scalarAt g.gridClock x ≐ scalarAt g.gridClock y ⋏ scalarAt g.logClock x ≐ scalarAt g.logClock y

ipra_subst sameSource [subst_scalarAt]
ipra_subst same [subst_scalarAt]

theorem shared (q d b r extra : PTm 1) (x a j : PTm n) :
    Γ ⊢[PRAAx] same (fixed q d b r extra) (base x) (atPoint x a j) := by
  have h (F : PTm 1) : Γ ⊢[PRAAx] scalarAt (lift F) (base x) ≐ scalarAt (lift F) (atPoint x a j) :=
    (lifted F x zero zero).eqTrans (lifted F x a j).eqSymm
  have cut : (fixed q d b r extra).source.cutoff = lift (RHContourShortGrid.cutoff q b r) := by
    simp [fixed,grid,RHContourShortGrid.source,lift,scalarAt]
  have mesh : (fixed q d b r extra).source.mesh = lift (RHContourShortGrid.mesh q d b r extra) := by
    simp [fixed,grid,RHContourShortGrid.source,lift,scalarAt]
  have hor : (fixed q d b r extra).source.horizon = lift (grid q d b r extra).source.horizon := by
    simp [fixed,grid,RHContourShortGrid.source,lift,scalarAt,pw]
  have clk : (fixed q d b r extra).gridClock = lift (RHContourShortGrid.gridClock q b r extra) := by
    simp [fixed,grid,lift,scalarAt]
  have log : (fixed q d b r extra).logClock = lift (RHContourShortGrid.logClock q d b r extra) := by
    simp [fixed,grid,lift,scalarAt]
  unfold same sameSource
  rw [cut,mesh,hor,clk,log]
  exact .andI (.andI (h d) (.andI (h q) (.andI (h _) (.andI (h _) (h _)))))
    (.andI (by simp [fixed,grid,scalarAt]; exact .eqRefl _) (.andI (h _) (h _)))

#print axioms lifted
#print axioms argument_at
#print axioms shared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQuery
