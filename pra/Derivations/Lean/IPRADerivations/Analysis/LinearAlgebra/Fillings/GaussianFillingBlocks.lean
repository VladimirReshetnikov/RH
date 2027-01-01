import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingJacobi
import IPRADerivations.Combinatorics.OccupancyTranspose
import IPRADerivations.Combinatorics.WeightedTests.BlockFiberMass

/-! # A family of diagrams in equal-width blocks

Allocate W columns for each of M groups. The c-th column of group j
has one box for each row longer than c. Unused columns have height zero,
with the empty initial selection. The ambient dimension R can be larger
than the number N of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient quotient_lt quotient_covers)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open GaussianFillingAction (dimensions assignedDimensions coordinateCount coordinateLength_at)
open GaussianInitialSelectors (initialRows subst_initialRows initial_in)
open GaussianRationalMatrixFiniteSums (scalarData)
open SpreadColumnBasis.Short (heights)
open TerminalFillingProductAction (columnData subst_columnData columnValid subst_columnValid fillingValid
  height subst_height dimension subst_dimension selection_transport)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W N R z i j c h : PTm n}

abbrev tag : PTm 2 := quotient

def column (N h : PTm n) := columnData zero zero (initialRows h) (initialRows h) N h

ipra_subst column

theorem column_shape (N h : PTm n) : Γ ⊢[PRAAx] sndT (column N h) ≐ pairT N h :=
  snd_pair _ _

theorem column_valid (hh : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] columnValid (column N h) := by
  have s := column_shape (Γ := Γ) N h
  have r := fst_pair (Γ := Γ) (scalarData zero zero (initialRows h) (initialRows h)) (pairT N h)
  exact .andI (selection_transport r.sndE.sndE.fstE s.sndE s.fstE (initial_in _ _ hh))
    (selection_transport r.sndE.sndE.sndE s.sndE s.fstE (initial_in _ _ hh))

def groups (M N : PTm n) := sequence (column (var 1) zero) M N

def columnHeight (f : PTm 2) (i W N z : PTm n) :=
  inst2 (Occupancy.transpose f) (rem i W) (pairT N (pairT (quo i W) z))

ipra_subst groups
ipra_subst columnHeight [rem,quo,subst_inst2,subst_ap2]

private def body (f : PTm 2) : PTm 2 :=
  let W := fstT (var 1)
  let N := fstT (sndT (var 1))
  let R := fstT (sndT (sndT (var 1)))
  let z := sndT (sndT (sndT (var 1)))
  column R (columnHeight f (var 0) W N z)

def diagram (f : PTm 2) (M W N R z : PTm n) :=
  sequence (body f) (M*W) (pairT W (pairT N (pairT R z)))

ipra_subst diagram

theorem groups_at (N : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] dimension (entry (groups M N) j) ≐ N := by
  have e : Γ ⊢[PRAAx] entry (groups M N) j ≐ column N zero := by
    ipra_seq hj [subst_column]
  exact ((congrSnd e).eqTrans (column_shape _ _)).fstE

theorem groups_dimensions (M N : PTm n) : Γ ⊢[PRAAx] dimensions (groups M N) M N := by
  unfold dimensions
  ipra_enter [hj] using [subst_groups,subst_dimension,subst_entry]
  exact le_congr (groups_at _ hj).eqSymm (.eqRefl _) (le_refl _)

theorem coordinate_count (M N : PTm n) :
    Γ ⊢[PRAAx] coordinateCount (groups M N) M ≐ M*(N*N) := by
  apply LeanProofs.IPRA.SumTactics.sum_const_of
  ipra_enter [hj] using [subst_groups]
  rw [coordinateLength_at]
  exact congrMul (groups_at _ hj) (groups_at _ hj)

theorem diagram_at (f : PTm 2) (N R z : PTm n) (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    Γ ⊢[PRAAx] entry (diagram f M W N R z) i ≐ column R (columnHeight f i W N z) := by
  ipra_seq hi [body,subst_column,subst_columnHeight]

theorem dimension_at (f : PTm 2) (N R z : PTm n) (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    Γ ⊢[PRAAx] dimension (entry (diagram f M W N R z) i) ≐ R :=
  ((congrSnd (diagram_at f N R z hi)).eqTrans (column_shape _ _)).fstE

theorem height_at (f : PTm 2) (N R z : PTm n) (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    Γ ⊢[PRAAx] height (entry (diagram f M W N R z) i) ≐ columnHeight f i W N z :=
  ((congrSnd (diagram_at f N R z hi)).eqTrans (column_shape _ _)).sndE

theorem block_height (f : PTm 2) (N R z : PTm n) (hj : Γ ⊢[PRAAx] lt j M)
    (hc : Γ ⊢[PRAAx] lt c W) :
    Γ ⊢[PRAAx] height (entry (diagram f M W N R z) (j*W+c)) ≐
      inst2 (Occupancy.transpose f) c (pairT N (pairT j z)) := by
  refine (height_at f N R z (Order.mul_add_lt_mul hj hc)).eqTrans ?_
  have q := BlockSum.qr_block (i := j) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hc)) hc
  exact congrInst2 _ q.andE₂ (congrPairT (.eqRefl _) (congrPairT q.andE₁ (.eqRefl _)))


theorem valid (f : PTm 2) (M W z : PTm n) (h : Γ ⊢[PRAAx] le N R) :
    Γ ⊢[PRAAx] fillingValid (diagram f M W N R z) (M*W) := by
  unfold fillingValid
  ipra_enter [hi] with [h] using [subst_diagram,subst_entry,subst_columnValid]
  ipra_scope i sh Δ shifting [N,R,z]
  ipra_rw [diagram_at f N' R' z' hi] using [subst_columnValid]
  exact column_valid (le_trans (Occupancy.transpose_le _ _ _ _) h)

theorem diagram_heights (f : PTm 2) (M W N R z : PTm n) :
    Γ ⊢[PRAAx] heights (diagram f M W N R z) (M*W) N := by
  unfold heights
  ipra_enter [hi] using [subst_diagram,subst_entry,subst_height]
  exact le_congr (height_at f _ _ _ hi).eqSymm (.eqRefl _) (Occupancy.transpose_le _ _ _ _)

theorem diagram_dimensions (f : PTm 2) (M W N R z : PTm n) :
    Γ ⊢[PRAAx] dimensions (diagram f M W N R z) (M*W) R := by
  unfold dimensions
  ipra_enter [hi] using [subst_diagram,subst_entry,subst_dimension]
  exact le_congr (dimension_at f _ _ _ hi).eqSymm (.eqRefl _) (le_refl _)

theorem tag_covers (M W : PTm n) : Γ ⊢[PRAAx] SpreadMassFibers.covers tag (M*W) M W :=
  quotient_covers _ _

theorem assigned (f : PTm 2) (M W N R z : PTm n) :
    Γ ⊢[PRAAx] assignedDimensions tag (diagram f M W N R z) (groups M R) (M*W) W := by
  unfold assignedDimensions
  ipra_enter [hi] using [subst_diagram,subst_groups,subst_entry,subst_dimension,subst_inst2]
  exact (dimension_at f _ _ _ hi).eqTrans (groups_at _ (quotient_lt hi)).eqSymm

#print axioms subst_column
#print axioms column_shape
#print axioms column_valid
#print axioms subst_groups
#print axioms subst_columnHeight
#print axioms subst_diagram
#print axioms groups_at
#print axioms groups_dimensions
#print axioms coordinate_count
#print axioms diagram_at
#print axioms dimension_at
#print axioms height_at
#print axioms block_height
#print axioms valid
#print axioms diagram_heights
#print axioms diagram_dimensions
#print axioms tag_covers
#print axioms assigned

end LeanProofs.IPRA.Analysis.GaussianFillingBlocks
