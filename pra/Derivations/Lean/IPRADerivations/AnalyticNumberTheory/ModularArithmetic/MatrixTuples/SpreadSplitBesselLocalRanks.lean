import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRankSearch
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselAxes

/-! # Local chart ranks for split coordinates

A faithful assignment of invertible tuples fixing the two coordinate
flags suffices. The tuple enumeration supplies the ranks, and the
bounded search on the stabilizer supplies the decoder. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis.RationalLatticeBox
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sends separates separatesFrom separates_at
  subst_separates)
open SpreadDualVolume (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j u a G J Z t h : PTm n} {A : PTm 2}

def axisImages (A : PTm 2) (G J Z q a t h r k f u : PTm n) :=
  let Q := Syn.shift q
  let D := Syn.shift a
  let R := Syn.shift r
  let K := Syn.shift k
  let T := inst2 A (var 0) (Syn.shift u)
  Fm.all (lt (var 0) (pw (pw Q D) D) ⟶
    stabilizes (Syn.shift G) (Syn.shift J) (Syn.shift Z) (readRect Q D D (var 0))
      Q D (Syn.shift t) (Syn.shift h) ⟶
    Tuple.valid Q (dimension R K) (Syn.shift f) T ⋏ fixedAxes Q R K (Syn.shift f) T)

ipra_subst axisImages [Syn.shift_subst,Syn.subst_shift,subst_stabilizes,subst_readRect,
  Tuple.subst_valid,subst_dimension,subst_fixedAxes]

theorem axisImages_at (w : Γ ⊢[PRAAx] axisImages A G J Z q a t h r k f u)
    (hi : Γ ⊢[PRAAx] lt i (pw (pw q a) a))
    (m : Γ ⊢[PRAAx] neg (inst2 memberProgram i (frameContext G J Z q a t h) ≐ zero)) :
    Γ ⊢[PRAAx] Tuple.valid q (dimension r k) f (inst2 A i u) ⋏ fixedAxes q r k f (inst2 A i u) := by
  ipra_elim w at i with [hi,stabilizes_of_member m] using [axisImages,subst_stabilizes,subst_readRect,
    Tuple.subst_valid,subst_dimension,subst_fixedAxes,subst_inst2]

def axisRank (A : PTm 2) : PTm 2 :=
  let e := fstT (var 1)
  Tuple.index (fstT e) (fstT (sndT e)) (sndT (sndT e)) (inst2 A (var 0) (sndT (var 1)))

def axisData (q r k f u : PTm n) := pairT (Tuple.args q (dimension r k) f) u

ipra_subst axisData [Tuple.subst_args,subst_dimension]

theorem axisRank_at (A : PTm 2) (q r k f u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (axisRank A) i (axisData q r k f u) ≐
      Tuple.index q (dimension r k) f (inst2 A i u) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,axisData q r k f u] (axisRank A) ≐ _
  simp only [axisRank,Tuple.subst_index,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold axisData Tuple.args
  ipra_rw* [fst_pair,snd_pair] using [Tuple.subst_index,subst_inst2]

def axisRanks (A : PTm 2) (G J Z q a t h r k f u : PTm n) :=
  searchRanks (axisRank A) G J Z q a t h (axisData q r k f u)

private theorem axisRank_inj (hq : Γ ⊢[PRAAx] le two q)
    (v : Γ ⊢[PRAAx] Tuple.valid q (dimension r k) f (inst2 A i u))
    (w : Γ ⊢[PRAAx] Tuple.valid q (dimension r k) f (inst2 A j u))
    (e : Γ ⊢[PRAAx] inst2 (axisRank A) i (axisData q r k f u) ≐
      inst2 (axisRank A) j (axisData q r k f u)) :
    Γ ⊢[PRAAx] inst2 A i u ≐ inst2 A j u := by
  ipra_rw [axisRank_at,axisRank_at] at e
  have c := Tuple.code_index hq v
  ipra_rw [e,Tuple.code_index hq w] at c using [Tuple.subst_code]
  exact c.eqSymm

theorem axisRanks_spec (hq : Γ ⊢[PRAAx] le two q)
    (w : Γ ⊢[PRAAx] axisImages A G J Z q a t h r k f u)
    (sep : Γ ⊢[PRAAx] separates memberProgram A A (pw (pw q a) a) (frameContext G J Z q a t h) u u) :
    let F := axisRanks A G J Z q a t h r k f u
    Γ ⊢[PRAAx] localRanks keep F.forward F.decode G J Z q a t h
      (Tuple.total q (dimension r k) f) (params q r k f) F.arg := by
  apply searchRanks_spec
  · unfold sends
    ipra_enter [hi,m] with [hq,w] using [subst_axisImages,subst_axisData,Tuple.subst_total,
      subst_dimension,subst_params,subst_frameContext]
    have im := axisImages_at w hi m
    ipra_rw* [axisRank_at] using [subst_inst2]
    exact accepted_of_axes hq im.andE₁ im.andE₂
  unfold separates separatesFrom
  ipra_enter [hi,m,hj,b,e,_copy] with [hq,w,sep] using [subst_axisImages,subst_axisData,
    subst_frameContext,subst_separates,subst_inst2]
  have same := axisRank_inj hq (axisImages_at w hi m).andE₁ (axisImages_at w hj b).andE₁ e
  exact separates_at sep hi m hj b same same

#print axioms axisRanks_spec

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
