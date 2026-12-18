import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PeriodicGroups
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetWidth

/-! # Rounding the retained cosets to whole source periods

Each group of four cosets contributes the same integral dimension.
Take the largest multiple of the source period that fits in the group
count. The discarded cosets fit in the fourth moment allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis.GaussianMatrixEnergy (columnGram)
open LeanProofs.IPRA.Analysis.RetainedBlocks (groups groups_spec)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedClasses (prefixTest)
open SpreadDualVolume (dimension)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f P b : PTm n}

def roundedGroups (q p r k f P : PTm n) :=
  groups (cosetCount q p r k f) P (num 4)

def sourceCopies (q p r k f P : PTm n) :=
  quo (cosetCount q p r k f) (P*num 4) * (num 4 * middleOrder q p k f * (pred q * pred p))

theorem rounded_cosets (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hP : Γ ⊢[PRAAx] le one P)
    (room : Γ ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*(P*num 4)) (cosetCount q p r k f)) :
    let C := roundedGroups q p r k f P
    let N := Simultaneous.total q p (dimension r k) f
    let w := prefixTest (Simultaneous.Samples.relation Rows.keep)
    let t := cosetData q p r k f C
    let W := cosetBasis q p r k f C
    let s := cosetWidth q p r k f C
    Γ ⊢[PRAAx] le one (sourceCopies q p r k f P) ⋏ (s ≐ P * sourceCopies q p r k f P) ⋏
      columnGram W N s ⋏ selectedRange w W s q p r k f t ⋏
      invariantSelection w q p r k f t ⋏ enoughSelected w q p r k f t b := by
  intro C N w t W s
  have e := groups_spec (A := pw b (num 4)+num 3) hP
    (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!) room
  have fit : Γ ⊢[PRAAx] le (C*num 4) (cosetCount q p r k f) := e.andE₂.andE₁
  have basis := coset_basis hq hp hr hf fit
  exact .andI (Common.one_le_mul _ _ e.andE₁ (coset_factor_pos f hq hp hk))
    (.andI (coset_width_multiple P hq hp hr hk hf fit)
      (.andI basis.andE₁ (.andI basis.andE₂
        (.andI (coset_invariant (C*num 4) hq.andE₁ hp.andE₁ r k f)
          (coset_enough hq.andE₁ hp.andE₁ fit e.andE₂.andE₂)))))

#print axioms rounded_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
