import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyDescent

/-! Generate all trace components by changing the basis in repeated
copies of a single reference block per component. A successful
unitriangular chain then suffices for the presentation at every
selected representative. Integrality and the local trace agreement
remain tests of the resulting form. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianScalarDeterminant (scalarDet)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (ordinary_at)
open SpreadNeighborBasisVolume (chain matrix subst_matrix)
open SpreadNeighborRepeatedTrace (tiles subst_tiles determinant)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def construct (Z : Family) (j t y : PTm n) :=
  let N := inst1 Z.size y
  let x := sndT y
  pull (tiles (inst2 Z.reference j x) (Z.width x) N) (matrix (inst2 Z.bases t y)) N

def generated (Z : Family) : Family :=
  {Z with ordinary := Z.construct (var 0) (fstT (var 1)) (sndT (var 1))}

ipra_subst construct [subst_inst1,subst_pull,subst_tiles,subst_width,subst_matrix]

theorem generated_at (Z : Family) (j t i x : PTm n) :
    let y := pairT i x
    let N := inst1 Z.size y
    Γ ⊢[PRAAx] inst2 Z.generated.ordinary j (pairT t y) ≐
      pull (tiles (inst2 Z.reference j x) (Z.width x) N) (matrix (inst2 Z.bases t y)) N := by
  intro y N
  have a : Γ ⊢[PRAAx] inst2 Z.generated.ordinary j (pairT t y) ≐ Z.construct j t y := by
    change Γ ⊢[PRAAx] Syn.subst ![j,pairT t y]
      (Z.construct (var 0) (fstT (var 1)) (sndT (var 1))) ≐ _
    simp only [subst_construct,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_rw [fst_pair,snd_pair] using [subst_construct]
  refine a.eqTrans ?_
  unfold construct y
  dsimp only
  ipra_rw [snd_pair] using [subst_pull,subst_tiles,subst_inst2,subst_width]

private theorem same_of_eq {X Y : PTm n} (N : PTm n) (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] same X Y N N := by
  ipra_rw [e] using [SpreadMatrixTrace.subst_same]
  ipra_enter [hi,hj] using [subst_cell]
  exact .eqRefl _

theorem basis_at (Z : Family) (A : Program) (t i x : PTm n) :
    let y := pairT i x
    let N := inst1 Z.size y
    (Γ ⊢[PRAAx] chain (inst2 Z.bases (A.reprAt t y) y) N) →
    (Γ ⊢[PRAAx] A.basisAt Z.generated t i x) := by
  intro y N c
  refine .andI (Z.size_at i x) (.andI c ?_)
  rw [ordinary_at]
  exact same_of_eq N (Z.generated_at zero (A.reprAt t y) i x)

theorem ordinary_determinant (Z : Family) (A : Program) (t i x : PTm n)
    (h : Γ ⊢[PRAAx] SpreadNeighborRankWeights.Program.referenceTests Z x) :
    let y := pairT i x
    let N := inst1 Z.size y
    (Γ ⊢[PRAAx] chain (inst2 Z.bases (A.reprAt t y) y) N) →
    (Γ ⊢[PRAAx] scalarDet (inst2 (A.ordinaryTable Z.generated) t y) N ≐
      signed (pw (inst1 Z.discriminant x) i) zero) := by
  intro y N c
  exact determinant h.andE₁ h.andE₂.andE₂ (Z.basis_at A t i x c)

#print axioms ordinary_determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family
