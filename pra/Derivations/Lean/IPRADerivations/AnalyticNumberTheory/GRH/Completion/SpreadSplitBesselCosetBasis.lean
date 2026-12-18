import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPackedBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassMask
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampleBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetMask

/-! # An isometric basis on four times C retained cosets

The packed basis is an explicit Gaussian rational matrix. Its column
count is determined by the trace of the cut on the chosen cosets. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations
open BoundedClasses (prefixTest pack prefix_count)
open GaussianMatrixEnergy (columnGram sampleBlock packedBasis packedWidth subst_sampleBlock
  subst_packedBasis subst_packedWidth repeated_samples packed_basis)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalCoordinateProjection (prefix_packing)
open Simultaneous
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field)
open Rows (params subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f C : PTm n}

def cosetCount (q p r k f : PTm n) :=
  BoundedClasses.size (Samples.relation Rows.keep) (Simultaneous.total q p (dimension r k) f)
    (Rows.data q p r k f)

def cosetSize (q p r k f : PTm n) :=
  Samples.length Rows.keep q p (dimension r k) f (params q r k f) (params p r k f)

def cosetData (q p r k f C : PTm n) :=
  BoundedClasses.data (Simultaneous.total q p (dimension r k) f) (C*num 4) (Rows.data q p r k f)

def cosetBlock (q p r k f : PTm n) :=
  sampleBlock Rows.keep averageCoeff q p (dimension r k) f (params q r k f) (params p r k f)
    (averageData q p r k f)

def cosetWidth (q p r k f C : PTm n) :=
  packedWidth (cosetBlock q p r k f) (cosetSize q p r k f) C

def cosetBasis (q p r k f C : PTm n) :=
  packedBasis (pack (Samples.relation Rows.keep) (Samples.place Rows.keep)) (cosetBlock q p r k f)
    (cosetSize q p r k f) C (Simultaneous.total q p (dimension r k) f) (cosetData q p r k f C)

ipra_subst cosetCount [BoundedClasses.subst_size,Simultaneous.subst_total,subst_dimension,Rows.subst_data]
ipra_subst cosetSize [Samples.subst_length,subst_dimension,subst_params]
ipra_subst cosetData [BoundedClasses.subst_data,Simultaneous.subst_total,subst_dimension,Rows.subst_data]
ipra_subst cosetBlock [subst_sampleBlock,subst_dimension,subst_params,subst_averageData]
ipra_subst cosetWidth [subst_packedWidth,subst_cosetBlock,subst_cosetSize]
ipra_subst cosetBasis [subst_packedBasis,subst_cosetBlock,subst_cosetSize,Simultaneous.subst_total,
  subst_dimension,subst_cosetData]

theorem coset_count_mul (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (r k f : PTm n) :
    Γ ⊢[PRAAx] cosetSize q p r k f * cosetCount q p r k f ≐ Simultaneous.total q p (dimension r k) f :=
  (BoundedClasses.size_mul (coset_uniform hq hp r k f)).eqSymm

theorem coset_basis (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hR : Γ ⊢[PRAAx] le (C*num 4) (cosetCount q p r k f)) :
    let W := cosetBasis q p r k f C
    let s := cosetWidth q p r k f C
    let w := prefixTest (Samples.relation Rows.keep)
    Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s ⋏
      selectedRange w W s q p r k f (cosetData q p r k f C) := by
  have u := coset_uniform hq.andE₁ hp.andE₁ r k f
  have e := prefix_packing u hR
  have rep := repeated_samples hq.andE₁ hp.andE₁ (Rows.size_pos r k f hp.andE₁) u hR
    (average_support f hq hp)
  exact packed_basis e.andE₁ e.andE₂.andE₁ e.andE₂.andE₂ rep (coset_orthogonal (C*num 4) hq hp hr hf)

theorem coset_width (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hR : Γ ⊢[PRAAx] le (C*num 4) (cosetCount q p r k f)) :
    Γ ⊢[PRAAx] rationalEq (natCode (cosetWidth q p r k f C))
      (multiply (natCode (cosetSize q p r k f * (C*num 4))) (density q p r k f)) := by
  have b := coset_basis hq hp hr hf hR
  have h := width_of_cut hq hp b.andE₁ b.andE₂
  have e := prefix_count (coset_uniform hq.andE₁ hp.andE₁ r k f) hR
  exact RationalDivision.rationalEq_trans h (RationalDivision.rationalEq_of_eq
    (RationalAlgebra.multiply_congr (GaussianRationalSyntheticBounds.natCode_congr e) (.eqRefl _)))

#print axioms coset_count_mul
#print axioms coset_basis
#print axioms coset_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
