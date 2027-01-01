import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCap
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEnergyProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCoordinateBlock
import IPRADerivations.Core.BlockSum

/-! # Consecutive coordinates of the square input matrices

A group of dimension m consumes m² coordinates in column-major
order. The offsets use the original dimensions and allow empty groups.
Reading from this single coordinate sequence preserves total energy. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (dimension subst_dimension)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.VariableBlocks (start subst_start index subst_index index_lt
  block slot block_index slot_index subst_block subst_slot)
open GaussianCoordinateBlock (reads subst_reads)
open GaussianFiniteSumSquaredNorm (normBody)
open GaussianMatrixEnergy (subst_total)
open RationalArgmin (subst_rationalLE rationalLE_congr reflexive)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalFiniteSum (sum subst_sum)
open RationalVariableBlocks (rows flatten)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E W M x p i j : PTm n} {f : PTm 2}

/-- Select the exact energy of each group for the filling gain bounds. -/
theorem energyTotals_self (E W M : PTm n) : Γ ⊢[PRAAx] energyTotals totalBody E W M (pairT E W) := by
  unfold energyTotals
  ipra_enter [_hp] using [subst_rationalLE,subst_total,subst_dimension,subst_entry,subst_inst2]
  exact rationalLE_congr (.eqRefl _) (totalBody_at _ _ _).eqSymm (reflexive _)

def coordinateLength : PTm 2 :=
  let m := dimension (entry (var 1) (var 0))
  m*m

def coordinateCount (E M : PTm n) := start coordinateLength M E

def coordinateIndex (E p i j : PTm n) :=
  index coordinateLength p (j * dimension (entry E p) + i) E

ipra_subst coordinateCount
ipra_subst coordinateIndex

theorem coordinateLength_at (E p : PTm n) :
    inst2 coordinateLength p E = dimension (entry E p) * dimension (entry E p) := by
  simp only [coordinateLength,inst2,PTm.subst_mul,subst_dimension,subst_entry,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem coordinateCount_succ (E p : PTm n) :
    let m := dimension (entry E p)
    Γ ⊢[PRAAx] coordinateCount E (succ p) ≐ coordinateCount E p + m*m := by
  simpa only [coordinateCount,start,coordinateLength_at] using sum_succ' (Γ := Γ) coordinateLength p E

theorem coordinateIndex_lt (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    Γ ⊢[PRAAx] lt (coordinateIndex E p i j) (coordinateCount E M) := by
  refine index_lt _ _ _ _ _ hp ?_
  rw [coordinateLength_at]
  exact Order.mul_add_lt_mul hj hi

def readsCoordinates (f : PTm 2) (E W M x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift M) ⟶
    let m := dimension (entry (Syn.shift E) (var 0))
    reads f (entry (Syn.shift W) (var 0)) m m (coordinateCount (Syn.shift E) (var 0)) (Syn.shift x))

ipra_subst readsCoordinates

theorem reads_at (h : Γ ⊢[PRAAx] readsCoordinates f E W M x) (hp : Γ ⊢[PRAAx] lt p M) :
    let m := dimension (entry E p)
    Γ ⊢[PRAAx] reads f (entry W p) m m (coordinateCount E p) x := by
  dsimp only
  ipra_elim h at p with [hp] using [readsCoordinates,subst_reads,subst_coordinateCount,subst_dimension,subst_entry]

theorem read_coordinate (h : Γ ⊢[PRAAx] readsCoordinates f E W M x) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    Γ ⊢[PRAAx] cell (entry W p) i j ≐ inst2 f (coordinateIndex E p i j) x :=
  GaussianCoordinateBlock.read_at (reads_at h hp) hi hj

theorem familyEnergy_of_reads (h : Γ ⊢[PRAAx] readsCoordinates f E W M x) :
    Γ ⊢[PRAAx] familyEnergy E W M ≐ sum (normBody f) (coordinateCount E M) x := by
  refine flatten coordinateLength totalBody (normBody f) M E (pairT E W) x ?_
  unfold rows
  ipra_enter [hp] with [h] using [subst_readsCoordinates,subst_start,subst_sum]
  rw [coordinateLength_at]
  exact (totalBody_at _ _ _).eqTrans (GaussianCoordinateBlock.energy (reads_at h hp))

private def matricesBody (f : PTm 2) : PTm 2 :=
  let E := fstT (var 1)
  let m := dimension (entry E (var 0))
  GaussianCoordinateBlock.matrix f m m (coordinateCount E (var 0)) (sndT (var 1))

def coordinateMatrices (f : PTm 2) (E M x : PTm n) :=
  sequence (matricesBody f) M (pairT E x)

ipra_subst coordinateMatrices

theorem coordinateMatrices_at (f : PTm 2) (E x : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    let m := dimension (entry E p)
    Γ ⊢[PRAAx] entry (coordinateMatrices f E M x) p ≐ GaussianCoordinateBlock.matrix f m m (coordinateCount E p) x := by
  dsimp only
  ipra_seq hp [matricesBody,GaussianCoordinateBlock.subst_matrix,subst_coordinateCount,subst_dimension,subst_entry]

theorem matrices_read (f : PTm 2) (E M x : PTm n) :
    Γ ⊢[PRAAx] readsCoordinates f E (coordinateMatrices f E M x) M x := by
  unfold readsCoordinates
  ipra_enter [hp] using [subst_coordinateMatrices]
  ipra_scope p sh Δ shifting [E,x]
  ipra_rw [coordinateMatrices_at f E' x' hp] using [subst_reads]
  exact GaussianCoordinateBlock.matrix_reads _ _ _ _ _

theorem coordinate_energy (f : PTm 2) (E M x : PTm n) :
    Γ ⊢[PRAAx] familyEnergy E (coordinateMatrices f E M x) M ≐ sum (normBody f) (coordinateCount E M) x :=
  familyEnergy_of_reads (matrices_read f E M x)

/-- Flatten an arbitrary input family by finding the unique block
containing the requested coordinate. -/
def coordinate (E W M t : PTm n) :=
  let p := block coordinateLength M t E
  let u := slot coordinateLength M t E
  let m := dimension (entry E p)
  cell (entry W p) (rem u m) (quo u m)

ipra_subst coordinate [rem,quo,subst_ap2,subst_cell,subst_entry,subst_dimension,subst_block,subst_slot]

def coordinateData (E W M : PTm n) := pairT E (pairT W M)

ipra_subst coordinateData

def coordinates : PTm 2 :=
  let y := sndT (var 1)
  coordinate (fstT (var 1)) (fstT y) (sndT y) (var 0)

theorem coordinates_at (E W M t : PTm n) :
    Γ ⊢[PRAAx] inst2 coordinates t (coordinateData E W M) ≐ coordinate E W M t := by
  unfold coordinateData
  ipra_eval! [coordinates,subst_coordinate]

theorem coordinate_at (W : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    Γ ⊢[PRAAx] coordinate E W M (coordinateIndex E p i j) ≐ cell (entry W p) i j := by
  have ht := Order.mul_add_lt_mul hj hi
  rw [← coordinateLength_at] at ht
  have hb := block_index _ _ _ _ _ hp ht
  have hs := slot_index _ _ _ _ _ hp ht
  have qr := BlockSum.qr_block (i := j) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi)) hi
  dsimp only [coordinate,coordinateIndex]
  ipra_rw [hs,hb,qr.andE₁,qr.andE₂] using [subst_cell,subst_entry,subst_dimension,rem,quo,subst_ap2]

theorem coordinates_read (E W M : PTm n) :
    Γ ⊢[PRAAx] readsCoordinates coordinates E W M (coordinateData E W M) := by
  unfold readsCoordinates reads GaussianCoordinateBlock.column
  ipra_enter [hp,hj,hi] using [subst_coordinateData,subst_coordinateCount,subst_cell,
    subst_entry,subst_dimension,subst_inst2]
  exact ((coordinates_at _ _ _ _).eqTrans (coordinate_at _ hp hi hj)).eqSymm

theorem familyEnergy_flat (E W M : PTm n) :
    Γ ⊢[PRAAx] familyEnergy E W M ≐ sum (normBody coordinates) (coordinateCount E M)
      (coordinateData E W M) :=
  familyEnergy_of_reads (coordinates_read E W M)

#print axioms energyTotals_self
#print axioms subst_coordinateCount
#print axioms subst_coordinateIndex
#print axioms coordinateLength_at
#print axioms coordinateCount_succ
#print axioms coordinateIndex_lt
#print axioms subst_readsCoordinates
#print axioms reads_at
#print axioms read_coordinate
#print axioms familyEnergy_of_reads
#print axioms subst_coordinateMatrices
#print axioms coordinateMatrices_at
#print axioms matrices_read
#print axioms coordinate_energy
#print axioms subst_coordinate
#print axioms subst_coordinateData
#print axioms coordinates_at
#print axioms coordinate_at
#print axioms coordinates_read
#print axioms familyEnergy_flat

end LeanProofs.IPRA.Analysis.GaussianFillingAction
