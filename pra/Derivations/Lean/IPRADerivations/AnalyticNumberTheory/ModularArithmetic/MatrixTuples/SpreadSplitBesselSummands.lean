import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRestrictedTuples
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselLocalRanks

/-! # Bessel coordinates from scalar summands of the lattice

At each place, the fixed primal and dual axes are expressed by
integral combinations of columns of the frame and its dual. Only
the frame is tested here, independently of the stabilizing matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalLatticeBox
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded (matrixEntry subst_matrixEntry)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul subst_integerRect)
open RationalMatrixAlgebra (matMul subst_matMul)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (cell subst_cell entry_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G J Z B P W C D X p a t h d r k f l i j : PTm n}

def frameAxes (G Z B P C D p a d t i j : PTm n) :=
  axisOf (matMul P Z d a t) (entry C j) p d t j ⋎
  axisOf (transpose (matMul (pairedRows G Z a t) B t a d) t d) (entry D i) p d t i

def frameRow (G Z B P C D p a t r k i : PTm n) :=
  let d := dimension (Syn.shift r) (Syn.shift k)
  Fm.all (lt (var 0) d ⟶ axis (Syn.shift r) (Syn.shift k) (Syn.shift i) (var 0) ⟶
    frameAxes (Syn.shift G) (Syn.shift Z) (Syn.shift B) (Syn.shift P) (Syn.shift C) (Syn.shift D)
      (Syn.shift p) (Syn.shift a) d (Syn.shift t) (Syn.shift i) (var 0))

def framePlace (G Z B P C D p a t r k : PTm n) :=
  Fm.all (lt (var 0) (dimension (Syn.shift r) (Syn.shift k)) ⟶
    frameRow (Syn.shift G) (Syn.shift Z) (Syn.shift B) (Syn.shift P) (Syn.shift C) (Syn.shift D)
      (Syn.shift p) (Syn.shift a) (Syn.shift t) (Syn.shift r) (Syn.shift k) (var 0))

def adapted (G Z B P C D p a t r k f : PTm n) :=
  let e := fun x => entry (Syn.shift x) (var 0)
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    framePlace (Syn.shift G) (Syn.shift Z) (e B) (e P) (e C) (e D)
      (Syn.shift p) (Syn.shift a) (Syn.shift t) (Syn.shift r) (Syn.shift k))

ipra_subst frameAxes [subst_axisOf,subst_transpose,subst_matMul,subst_pairedRows,subst_entry]
ipra_subst frameRow [Syn.shift_subst,Syn.subst_shift,subst_dimension,subst_axis,subst_frameAxes]
ipra_subst framePlace [Syn.shift_subst,Syn.subst_shift,subst_dimension,subst_frameRow]
ipra_subst adapted [Syn.shift_subst,Syn.subst_shift,subst_framePlace,subst_entry]

theorem adapted_at (u : Γ ⊢[PRAAx] adapted G Z B P C D p a t r k f)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (ax : Γ ⊢[PRAAx] axis r k i j) :
    Γ ⊢[PRAAx] frameAxes G Z (entry B l) (entry P l) (entry C l) (entry D l)
      p a (dimension r k) t i j := by
  have v : Γ ⊢[PRAAx] framePlace G Z (entry B l) (entry P l) (entry C l) (entry D l) p a t r k := by
    ipra_elim u at l with [hl] using [adapted,subst_framePlace,subst_entry]
  have w : Γ ⊢[PRAAx] frameRow G Z (entry B l) (entry P l) (entry C l) (entry D l) p a t r k i := by
    ipra_elim v at i with [hi] using [framePlace,subst_frameRow,subst_dimension]
  ipra_elim w at j with [hj,ax] using [frameRow,subst_dimension,subst_axis,subst_frameAxes]

theorem frame_digit (hp : Γ ⊢[PRAAx] le two p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h) (x : Γ ⊢[PRAAx] integerRect X a a)
    (m : Γ ⊢[PRAAx] stabilizes G J Z X p a t h)
    (s : Γ ⊢[PRAAx] scalarSummand J B P W p a d h)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (u : Γ ⊢[PRAAx] frameAxes G Z B P C D p a d t i j) :
    Γ ⊢[PRAAx] matrixEntry p d (rectKey (restrictTo B P X a d) d d p) i j ≐ eqb i j := by
  have pos := le_trans Common.one_le_two hp
  have w := s.andE₁
  have b := w.andE₁
  have v := w.andE₂.andE₁
  have y := restrict_integer w x
  have z := frame.andE₂.andE₂
  have e := commutes_summand pos frame.andE₂.andE₁ x s m.andE₂.andE₂.andE₂
  have cols := restrict_columns pos w x z e m.andE₂.andE₁
  have dual := fixes_paired pos frame.andE₁ x z m.andE₂.andE₂.andE₁ m.andE₂.andE₁
  have a := integer_mul v z
  have h := pairedRows_integer frame.andE₁ z
  have rows := restrict_rows pos w x h e dual
  have c := integer_mul h b
  refine (rectKey_matrixEntry _ pos hi hj).eqTrans ?_
  unfold frameAxes at u
  ipra_cases u as [left,right] with [hp,y,a,c,cols,rows,hi,hj]
  · exact fixed_column_digit hp y a cols left hi hj
  exact fixed_row_digit hp y c rows right hi hj

theorem summand_axes (hp : Γ ⊢[PRAAx] le two p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h) (x : Γ ⊢[PRAAx] integerRect X a a)
    (m : Γ ⊢[PRAAx] stabilizes G J Z X p a t h)
    (s : Γ ⊢[PRAAx] summands J B P W p a (dimension r k) h f)
    (u : Γ ⊢[PRAAx] adapted G Z B P C D p a t r k f) :
    Γ ⊢[PRAAx] fixedAxes p r k f (restrictedTuple B P X p a (dimension r k) f) := by
  unfold fixedAxes axisPlace axisRow
  ipra_enter [hl,hi,hj,ax] with [hp,frame,x,m,s,u] using [subst_integralFrame,subst_integerRect,
    subst_stabilizes,subst_summands,subst_dimension,subst_axis,subst_cell,subst_restrictedTuple,
    subst_eqb,subst_adapted]
  refine (entry_cell _ _ _ _ _).eqSymm.eqTrans ?_
  ipra_rw [restrictedTuple_get _ _ _ _ _ (le_trans Common.one_le_two hp) hl] using [subst_matrixEntry]
  exact frame_digit hp frame x m (summands_at s hl) hi hj (adapted_at u hl hi hj ax)

theorem summand_images (hp : Γ ⊢[PRAAx] le two p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (s : Γ ⊢[PRAAx] summands J B P W p a (dimension r k) h f)
    (u : Γ ⊢[PRAAx] adapted G Z B P C D p a t r k f) :
    Γ ⊢[PRAAx] axisImages restrictionMap G J Z p a t h r k f (coordinates B P p a (dimension r k) f) := by
  unfold axisImages
  ipra_enter [_hi,m] with [hp,frame,s,u] using [subst_integralFrame,subst_stabilizes,subst_readRect,
    subst_summands,subst_dimension,subst_adapted,subst_coordinates,subst_inst2,Tuple.subst_valid,subst_fixedAxes]
  ipra_rw* [restrictionMap_at] using [Tuple.subst_valid,subst_fixedAxes]
  exact .andI (restrictedTuple_valid hp frame.andE₂.andE₁ (readRect_integer _ _ _ _) s
    m.andE₁ m.andE₂.andE₂.andE₂) (summand_axes hp frame (readRect_integer _ _ _ _) m s u)

#print axioms summand_images

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
