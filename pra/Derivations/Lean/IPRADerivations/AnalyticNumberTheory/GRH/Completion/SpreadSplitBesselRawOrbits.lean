import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRawRows

/-! Derive covariance of the entire error table from the two
left multiplication identities before subtraction. The selected
rows need a left inverse but their translates may overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open SpreadGramError (centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read chain flip pre post)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadRestriction (inclusion subst_inclusion)
open GaussianRationalPermutationSum (range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftRows (f loc H A : PTm 2) (V G d u h a i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift d
    let r := inst2 f (inst2 loc (Syn.shift i) (Syn.shift u)) (pairT (var 0) (Syn.shift u))
    same (inst2 H r (Syn.shift h))
      (rightMap (Syn.shift V) (inst2 A (var 0) (Syn.shift a)) L L L) L L)

def equivariant (f loc V H W A U : PTm 2) (J G d u h w a z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let R := inst2 V (var 0) (Syn.shift u)
    isometry R (Syn.shift d) ⋏
    leftRows f loc H A R (Syn.shift G) (Syn.shift d) (Syn.shift u) (Syn.shift h) (Syn.shift a) (var 0) ⋏
    leftRows f loc W U R (Syn.shift G) (Syn.shift d) (Syn.shift u) (Syn.shift w) (Syn.shift z) (var 0))

ipra_subst leftRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst equivariant [Syn.subst_shift,Syn.shift_subst]

theorem raw_orbit (f inv loc H W A U : PTm 2) (B G d u x h w a z V i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt (inst2 loc i u) B)
    (r : Γ ⊢[PRAAx] rowAction f inv G B x u)
    (c : Γ ⊢[PRAAx] leftRows f loc H A V G d u h a i)
    (b : Γ ⊢[PRAAx] leftRows f loc W U V G d u w z i) :
    Γ ⊢[PRAAx] orbitRow f loc (discrepancy A U) (rawTable H W B d h w) V G d u (rawData d a z) i := by
  unfold orbitRow
  ipra_enter [hg] with [hd,hi,r] using [subst_rowAction,subst_rawData,subst_rawTable,
    subst_flattened,subst_rightMap]
  have hj := range_at _ _ _ _ (row_action_at r hg).andE₁.andE₁ hi
  exact raw_row _ _ _ _ _ _ _ _ _ _ _ _ _ hd hj (c.allOpen.wk.impE hg) (b.allOpen.wk.impE hg)

theorem raw_orbits (f inv loc back V H W A U : PTm 2) (J G B d u x h w a z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (inc : Γ ⊢[PRAAx] inclusion loc back J B u)
    (r : Γ ⊢[PRAAx] rowAction f inv G B x u)
    (c : Γ ⊢[PRAAx] equivariant f loc V H W A U J G d u h w a z) :
    Γ ⊢[PRAAx] orbitValues f loc V (discrepancy A U) (rawTable H W B d h w) J G d u (rawData d a z) := by
  unfold orbitValues
  ipra_enter [hi] with [hd,inc,r] using [subst_inclusion,subst_rowAction,subst_rawData,subst_rawTable,
    subst_isometry,subst_orbitRow]
  have v := c.allOpen.wk.impE hi
  have hj := (SpreadRestriction.image _ _ _ _ _ _ inc hi).andE₁
  exact .andI v.andE₁ (raw_orbit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hj r v.andE₂.andE₁ v.andE₂.andE₂)

#print axioms raw_orbits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
