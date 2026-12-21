import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCharacterTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter

/-! # Reading the Bessel model on diagonal entries

On the active fiber, the source classes and Bessel coordinates all
use the same diagonal value. It is zero off the unipotent support.
On the support, read the real part of either the corrected phase
sample or the normalized rational reference. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factor factorModulus factorRank subst_factorModulus subst_factorRank)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixTraceAndProjectors (constantDiagonal subst_constantDiagonal trace_constant subst_matTrace)
open RationalProjectedEnergy (ProjectionData)
open GaussianRationalHorner (qzero subst_qzero)
open SpreadSplit.Dilation (slot phase subst_slot subst_phase)
open SpreadClassPairing (character)
open SpreadKrylov (cut subst_cut)
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (field groupWord groupFactor tracesOn subst_groupWord subst_groupFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool} {q p r k f s x a : PTm n} {B : PTm 2}

def sampledAt (p r k f a i : PTm n) :=
  let w := groupWord p (dimension r k) f i
  cut (slot p r k f w) (pw p (upper r k*f)) (sample a p (phase p r k f w)) qzero

ipra_subst sampledAt [pw,subst_ap2,subst_cut,subst_sample,subst_qzero]

theorem sampled_value (p r k f s a z i : PTm n) :
    Γ ⊢[PRAAx] value p r k f s (datum p r k f s a z) i ≐ sampledAt p r k f a i := by
  unfold value Dilation.response sampledAt
  ipra_rw [table_at,clock_at,modulus_at p (dimension r k) f (packet r k s a z)]
    using [subst_sample,subst_cut]

def diagonalValueAt (reference : Bool) (p r k f a i : PTm n) :=
  fstT (if reference then rationalAt p r k f i else sampledAt p r k f a i)

theorem subst_diagonalValueAt {m : ℕ} (σ : Fin n → PTm m) (reference : Bool) (p r k f a i : PTm n) :
    Syn.subst σ (diagonalValueAt reference p r k f a i) =
      diagonalValueAt reference (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ k) (Syn.subst σ f)
        (Syn.subst σ a) (Syn.subst σ i) := by
  cases reference <;> simp only [diagonalValueAt,subst_fstT,subst_rationalAt,subst_sampledAt,
    Bool.false_eq_true,ite_false,ite_true]

def diagonalTest (side reference : Bool) (B : PTm 2) (q p r k f s x a : PTm n) :=
  let d := dimension (Syn.shift r) (Syn.shift k)
  let m := factorModulus side (Syn.shift q) (Syn.shift p)
  let i := groupFactor side (Syn.shift q) (Syn.shift p) d (Syn.shift f) (var 0)
  Fm.all (lt (var 0) (Simultaneous.total (Syn.shift q) (Syn.shift p) d (Syn.shift f)) ⟶
    (factorRank (!side) (Syn.shift q) (Syn.shift p) d (Syn.shift f) (var 0) ≐ zero) ⟶
    constantDiagonal (inst2 B (var 0) (Syn.shift x)) (Syn.shift s)
      (diagonalValueAt reference m (Syn.shift r) (Syn.shift k) (Syn.shift f) (Syn.shift a) i))

ipra_subst diagonalTest [subst_dimension,subst_factorRank,subst_factorModulus,subst_groupFactor,
  subst_diagonalValueAt,subst_constantDiagonal,subst_inst2,Simultaneous.subst_total,
  Syn.subst_shift,Syn.shift_subst]

theorem sampled_traces (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] diagonalTest side false B q p r k f s x a) :
    let m := factorModulus side q p
    let u := datum m r k f s a zero
    Γ ⊢[PRAAx] tracesOn side B (scaledReal (character (action zero))) q p (dimension r k) f s x
      (realData s (pairT s u)) := by
  dsimp only
  unfold tracesOn
  ipra_enter [hi,hit] with [hs] using [subst_factorRank,subst_dimension,subst_groupFactor,
    subst_inst2,subst_matTrace,subst_rationalEq,subst_realData,subst_datum,subst_factorModulus]
  ipra_scope i sh Δ shifting [q,p,r,k,f,s,a]
  let m := factorModulus side q' p'
  let j := groupFactor side q' p' (dimension r' k') f' i
  have e := trace_constant ((h.allOpen.wk.wk.impE hi).impE hit)
  exact rationalEq_of_eq ((sample_trace_at zero m r' k' f' s' a' zero j hs).eqTrans
    ((multiply_congr (.eqRefl _) (congrFst (sampled_value m r' k' f' s' a' zero j))).eqTrans e.eqSymm))

theorem reference_traces (h : Γ ⊢[PRAAx] diagonalTest side true B q p r k f s x zero) :
    let m := factorModulus side q p
    Γ ⊢[PRAAx] tracesOn side B (scaledReal normalizedPhase) q p (dimension r k) f s x
      (realData s (Dilation.key m r k f zero)) := by
  dsimp only
  unfold tracesOn
  ipra_enter [hi,hit] using [subst_factorRank,subst_dimension,subst_groupFactor,subst_inst2,subst_matTrace,
    subst_rationalEq,subst_realData,Dilation.subst_key,subst_factorModulus]
  ipra_scope i sh Δ shifting [q,p,r,k,f,s]
  let m := factorModulus side q' p'
  let j := groupFactor side q' p' (dimension r' k') f' i
  have e := trace_constant ((h.allOpen.wk.wk.impE hi).impE hit)
  exact rationalEq_of_eq ((reference_trace_at m r' k' f' s' zero j).eqTrans e.eqSymm)

theorem sampled_of_diagonal (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hs : Γ ⊢[PRAAx] le one s) (hf : Γ ⊢[PRAAx] le (two*f) (pred (factorModulus side q p)))
    (read : Γ ⊢[PRAAx] diagonalTest side false D.model q p r k f s D.modelArg a) :
    let N := Simultaneous.total q p (dimension r k) f
    let u := Simultaneous.args q p (dimension r k) f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u :=
  sampled_character_test (U := zero) D a zero hq hp hs hf (sampled_traces hs read)

theorem reference_of_diagonal (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hf : Γ ⊢[PRAAx] le (two*f) (pred (factorModulus side q p)))
    (read : Γ ⊢[PRAAx] diagonalTest side true D.model q p r k f s D.modelArg zero) :
    let N := Simultaneous.total q p (dimension r k) f
    let u := Simultaneous.args q p (dimension r k) f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u :=
  reference_character_test D zero hq hp hf (reference_traces read)

#print axioms sampled_of_diagonal
#print axioms reference_of_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
