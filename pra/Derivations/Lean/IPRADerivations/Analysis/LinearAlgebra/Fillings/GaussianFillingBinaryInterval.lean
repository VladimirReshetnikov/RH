import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBinaryDimension
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingInterlacing
import IPRADerivations.Combinatorics.OccupancyPlateau
import IPRADerivations.Combinatorics.OccupancyTransposeDrop

/-! # From a gap in the row lengths to independent evaluations

A common interval between two consecutive row lengths supplies slots
of the same height in every group. The bit tests only require the size
and location of that interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (decreasing interlaced subst_interlaced
  interlaced_decreasing transpose_between)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianFillingAction (paired)
open GaussianFillingBlocks (tag diagram block_height)
open GaussianFillingBranch (interlacedBlocks)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingProductAction (height)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)

variable {u v : PTm 2}

theorem lower_decreasing {n : ℕ} {Γ : List (Fm PTm n)} {f N x y p : PTm n}
    (link : Γ ⊢[PRAAx] interlacedBlocks v u f N y x) (hp : Γ ⊢[PRAAx] lt p f) :
    Γ ⊢[PRAAx] decreasing u N (pairT p x) := by
  have h : Γ ⊢[PRAAx] interlaced v u N (pairT p y) (pairT p x) := by
    ipra_elim link at p with [hp] using [interlacedBlocks,subst_interlaced]
  exact (interlaced_decreasing h).andE₂

theorem interval_height {n : ℕ} {Γ : List (Fm PTm n)} {A B L W i N f x p a b : PTm n}
    (m : PTm n) (d : Γ ⊢[PRAAx] decreasing u N (pairT p x))
    (hi : Γ ⊢[PRAAx] lt (succ i) N) (lo : Γ ⊢[PRAAx] le (inst2 u (succ i) (pairT p x)) L)
    (top : Γ ⊢[PRAAx] le (L+A*B) (inst2 u i (pairT p x))) (width : Γ ⊢[PRAAx] le (L+A*B) W)
    (hp : Γ ⊢[PRAAx] lt p f) (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] height (entry (diagram u f W N m x) (index L W B p a b)) ≐ succ i := by
  have pos := position_lt width ha hb
  exact (block_height u N m x hp pos).eqTrans
    (transpose_between d hi (le_trans lo (le_add_right _ _)) (position_lt top ha hb))

theorem dimension_of_interval {M : PRAModel} {z : M.V} {f W A B L N m i P K U Z : PTm 1}
    (x : PTm 1) (gen : Generated M z) (fit : le N m ∈ theory M z)
    (width : le (L+A*B) W ∈ theory M z) (hi : lt (succ i) N ∈ theory M z)
    (head : le A (succ i) ∈ theory M z) (room : le (succ i+two*B) m ∈ theory M z)
    (gap : ∀ p, lt p f ∈ theory M z →
      decreasing u N (pairT p x) ∈ theory M z ∧
      le (inst2 u (succ i) (pairT p x)) L ∈ theory M z ∧
      le (L+A*B) (inst2 u i (pairT p x)) ∈ theory M z) :
    let E := paired tag (diagram u f W N m x) (f*W) m W
    markedRowsValid E P (f*W) K ∈ theory M z →
    (diagramCertificateBit E P (diagramRadix E (f*W)) (f*W) K U Z ≐ one) ∈ theory M z →
    le (pw two (A*B*f)) K ∈ theory M z := by
  intro E hp cert
  refine dimension u N x gen fit width head room ?_ hp cert
  intro p a b high ha hb
  obtain ⟨d,lo,top⟩ := gap p high
  ipra_derive [high,ha,hb,hi,d,lo,top,width]
  exact interval_height m d hi lo top width high ha hb

#print axioms lower_decreasing
#print axioms interval_height
#print axioms dimension_of_interval

end LeanProofs.IPRA.Analysis.GaussianFillingBinary
