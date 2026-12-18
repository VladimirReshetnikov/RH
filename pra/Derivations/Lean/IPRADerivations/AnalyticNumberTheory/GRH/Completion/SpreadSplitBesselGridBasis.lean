import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGridFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutedFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridPermutation

/-! # A denominator-controlled basis on the selected cosets

The phase permutation identifies a single coset with repeated centered
grids. Move the four-copy frame back through that permutation, then pack
one frame for every group of four cosets. This preserves its denominator
and realizes the same cut and width used in the Bessel estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedClasses (prefixTest pack)
open GaussianMatrixEnergy (columnGram subst_columnGram columnGram_of_real rangeKernel_of_real
  repeated_samples)
open GaussianRationalSyntheticBounds (natCode)
open RationalCenteredFrame (gridWidth gridDenominator repeatedBasis subst_repeatedBasis subst_gridWidth
  repeated_laws denominator_positive)
open RationalCoordinateProjection (packedFrame unpermuteFrame subst_packedFrame subst_unpermuteFrame
  scaledFrame frameCopies subst_scaledFrame subst_frameCopies unpermute_frame packed_frame prefix_packing)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat)
open Simultaneous
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q : PTm 2} {q p r k f R C z : PTm n}

def gridBlockBasis (P : PTm 2) (q p r k f R z : PTm n) :=
  let M := middleOrder q p k f
  unpermuteFrame P (repeatedBasis q p R M) (cosetSize q p r k f) (num 4) (M*gridWidth q p) z

def gridCosetBasis (P : PTm 2) (q p r k f C R z : PTm n) :=
  packedFrame (pack (Samples.relation Rows.keep) (Samples.place Rows.keep))
    (gridBlockBasis P q p r k f R z) (cosetSize q p r k f) (num 4) C
    (Simultaneous.total q p (dimension r k) f) (middleOrder q p k f*gridWidth q p)
    (cosetData q p r k f C)

ipra_subst gridBlockBasis [subst_unpermuteFrame,subst_repeatedBasis,subst_middleOrder,subst_cosetSize,
  subst_gridWidth]
ipra_subst gridCosetBasis [subst_packedFrame,subst_gridBlockBasis,subst_cosetSize,
  Simultaneous.subst_total,subst_dimension,subst_middleOrder,subst_gridWidth,subst_cosetData]

theorem grid_block_basis (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gridPermutation P Q q p r k f R z) :
    let h := cosetSize q p r k f
    Γ ⊢[PRAAx] scaledFrame (gridBlockBasis P q p r k f R z)
      (frameCopies (cosetBlock q p r k f) h h (num 4))
      (natCode (gridDenominator q p R)) (h*num 4) (middleOrder q p k f*gridWidth q p) := by
  dsimp only [gridBlockBasis]
  ipra_rw [hg.andE₂.andE₁] using [subst_scaledFrame,subst_frameCopies,subst_unpermuteFrame]
  have e := repeated_laws (middleOrder q p k f) hq hp hR
  exact unpermute_frame hg.andE₁ hg.andE₂.andE₂ (.andI e.andE₂.andE₂ (.andI e.andE₁ e.andE₂.andE₁))

theorem grid_coset_basis (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)
    (hC : Γ ⊢[PRAAx] le (C*num 4) (cosetCount q p r k f))
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gridPermutation P Q q p r k f R z) :
    let N := Simultaneous.total q p (dimension r k) f
    let s := cosetWidth q p r k f C
    let A := gridCosetBasis P q p r k f C R z
    let W := RationalRowSpanGaussianEmbedding.matrix A N s
    let d := gridDenominator q p R
    let w := prefixTest (Samples.relation Rows.keep)
    Γ ⊢[PRAAx] le one d ⋏ integerRect (scaleMat (natCode d) A N s) N s ⋏
      columnGram W N s ⋏ selectedRange w W s q p r k f (cosetData q p r k f C) := by
  have u := coset_uniform hq.andE₁ hp.andE₁ r k f
  have e := prefix_packing u hC
  have rep := repeated_samples hq.andE₁ hp.andE₁ (Rows.size_pos r k f hp.andE₁) u hC
    (average_support f hq hp)
  have a := packed_frame e.andE₁ e.andE₂.andE₁ e.andE₂.andE₂ rep
    (coset_orthogonal (C*num 4) hq hp hr hf) (grid_block_basis hq.andE₁ hp.andE₁ hR hg)
  have width : Γ ⊢[PRAAx] cosetWidth q p r k f C ≐ (middleOrder q p k f*gridWidth q p)*C :=
    (coset_width_exact hq hp hr hk hf hC).eqTrans (by unfold gridWidth; ipra_ring)
  dsimp only
  ipra_rw [width] using [subst_integerRect,subst_scaleMat,subst_columnGram,subst_selectedRange,
    RationalRowSpanGaussianEmbedding.subst_matrix]
  exact .andI (denominator_positive hq.andE₁ hp.andE₁ hR) (.andI a.andE₁
    (.andI (columnGram_of_real a.andE₂.andE₁) (rangeKernel_of_real a.andE₂.andE₂)))

#print axioms grid_block_basis
#print axioms grid_coset_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
