import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReferenceGram

/-! Install the primal and dual columns of every generated class.
The only rectangular input is a frame at the one-summand level.
A class uses copies of those columns followed by its own scaled
basis or the adjoint of the computed inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceFamily.Family (subst_width)
open SpreadNeighborBasisVolume (expanded inverse subst_expanded subst_inverse)
open SpreadNeighborFiniteGroup (Frames)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (previous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Chart where
  rows : PTm 1
  primal : PTm 1
  dual : PTm 1

namespace Chart

def root (K : Chart) (Z : Family) (x : PTm n) :=
  let b := inst1 K.rows x
  let m := Z.width x
  let H := inst1 K.primal x
  let U := inst1 K.dual x
  le one m ⋏ same (inst2 Z.reference zero x) (gram H b m) m m ⋏
    identityCells (rightMap (adjoint U b m) H m b m) m

def multiplier (Z : Family) (y : PTm n) := succ (pred (inst1 Z.split (inst1 previous y)))

def columns (K : Chart) (Z : Family) (t i x : PTm n) :=
  let y := pairT i x
  let b := inst1 K.rows x
  let m := Z.width x
  let N := m*i
  let X := expanded (inst2 Z.bases t y) (multiplier Z y) N
  rightMap (copies (inst1 K.primal x) b m i) X (b*i) N N

def partners (K : Chart) (Z : Family) (t i x : PTm n) :=
  let y := pairT i x
  let b := inst1 K.rows x
  let m := Z.width x
  let N := m*i
  let Y := inverse (inst2 Z.bases t y) (multiplier Z y) N
  rightMap (copies (inst1 K.dual x) b m i) (adjoint Y N N) (b*i) N N

def frames (K : Chart) (Z : Family) : Frames :=
  ⟨K.columns Z (var 0) (fstT (var 1)) (sndT (var 1)),
   K.partners Z (var 0) (fstT (var 1)) (sndT (var 1))⟩

def height (K : Chart) : PTm 1 := inst1 K.rows (sndT (var 0)) * fstT (var 0)

def install (K : Chart) (Z : Family) (A : Program) : Program :=
  {A with frameRows := K.height, base := {A.base with frames := K.frames Z}}

ipra_subst root [subst_inst1,subst_width,subst_same,subst_gram,subst_identityCells,subst_rightMap,subst_adjoint]
ipra_subst multiplier [subst_inst1]
ipra_subst columns [subst_width,subst_expanded,subst_multiplier,subst_copies,subst_rightMap,subst_inst1]
ipra_subst partners [subst_width,subst_inverse,subst_multiplier,subst_copies,subst_rightMap,subst_adjoint,subst_inst1]

theorem columns_at (K : Chart) (Z : Family) (t i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (K.frames Z).columns t (pairT i x) ≐ K.columns Z t i x := by
  simp only [frames,inst2,subst_columns,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_columns]

theorem partners_at (K : Chart) (Z : Family) (t i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (K.frames Z).dual t (pairT i x) ≐ K.partners Z t i x := by
  simp only [frames,inst2,subst_partners,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_partners]

theorem height_at (K : Chart) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 K.height (pairT i x) ≐ inst1 K.rows x*i := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] K.height ≐ _
  simp only [height,PTm.subst_mul,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [fst_pair,snd_pair] using [subst_inst1]

#print axioms columns_at
#print axioms partners_at

end Chart
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram
