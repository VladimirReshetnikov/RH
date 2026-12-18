import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFamily
import IPRADerivations.Foundations.SubstitutionRetraction

/-! # Use a single-parameter estimate at every index of a family

Code the index and the old parameter as one natural. All assumptions
are reindexed by the two projections, so an estimate with the original
one-parameter interface suffices under the bounded index guard. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (matrix at_pair)
open LeanProofs.IPRA.Foundations.SubstitutionRetraction (paired coordinates)
open LeanProofs.IPRA.Analysis.SignedBlocks (subst_zle)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

def atIndex (t : PTm 1) := scalarAt t (sndT (var 0 : PTm 1))
def atIndexZ (t : ZT 1) := t.subst fun _ => sndT (var 0 : PTm 1)

def Scale.index (s : Scale) : Scale :=
  ⟨atIndex s.K,atIndex s.U,atIndex s.F,atIndex s.c,atIndex s.N,sndB s.w⟩

def row (A : ZB) (u : PTm 2) : ZB :=
  let term := fun t => inst2 (t*u) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
  ⟨term A.pos,term A.neg⟩

def indexed (Γ : List (Fm PTm 1)) (m : PTm 1) :=
  (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map fun A => A.subst coordinates

def realAt (a : ZB) := a.val (fstT (var 0 : PTm 1)) (sndT (var 0))

private theorem component {n : ℕ} (b : PTm 2) (p y : PTm n) :
    inst2 (inst2 b (fstT (var 1)) (pairT (var 0) (sndT (var 1)))) p y =
      inst2 b (fstT y) (pairT p (sndT y)) := by
  change Syn.subst ![p,y] (inst2 b _ _) = _
  rw [subst_inst2]
  simp only [subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem read_row {n : ℕ} {Δ : List (Fm PTm n)} (R : ZB) (u w : PTm 2) (N y : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((matrix R u w).rowBody.sum N (pairT (fstT y) (sndT y)))
      ((weighted (row R u) (sndB w)).sum N y) := by
  apply ZT.derive
  apply ZB.toZ_sum_congr
  ipra_enter [_hj]
  apply ZT.derive
  rw [ZT.toZ_eq ((matrix R u w).rowBody_val _ _ _),ZT.toZ_eq (at_pair R u w _ _ _)]
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZB.toZ_val,weighted,row,inst2_mul,inst2_sndB,component,Q.mk_mul,map_mul]
  ring

theorem index_column (M L : PTm 1) :
    sndB (column M L) = column (atIndex M) (atIndex L) := by
  simp only [sndB,column,GRH.TerminalGainWeight.subst_log,atIndex,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,scalarAt,Syn.subst_subst,subst_sndT]

private theorem unshift (t : PTm 1) : Syn.subst coordinates (Syn.shift t) = atIndex t := by
  unfold Syn.shift atIndex scalarAt
  rw [Syn.subst_subst]
  congr 1
  funext i
  fin_cases i
  rfl

theorem index_lt (m : PTm 1) : indexed Γ m ⊢[PRAAx] lt (fstT (var 0)) (atIndex m) := by
  have h : indexed Γ m ⊢[PRAAx] (lt (var 0) (Syn.shift m)).subst coordinates := Prf.hyp0
  rw [subst_lt,Syn.subst_var,unshift] at h
  exact h

theorem at_index (m : PTm 1) {A : Fm PTm 1} (h : Γ ⊢[PRAAx] A) :
    indexed Γ m ⊢[PRAAx] A.subst (fun _ => sndT (var 0)) := by
  have p := (h.shift.wk (ψ := lt (var 0) (Syn.shift m))).subst coordinates
  have sub : (fun i : Fin 1 => Syn.subst coordinates (var i.succ)) =
      fun _ => sndT (var 0 : PTm 1) := by
    funext i
    fin_cases i
    rfl
  rw [Fm.shift,Fm.subst_subst,sub] at p
  exact p

private theorem unshiftZ (t : ZT 1) :
    (t.subst (fun i => var i.succ)).subst coordinates = atIndexZ t := by
  exact congrArg₂ ZT.mk (unshift t.pos) (unshift t.neg)

theorem factors_of_indexed {s : Scale} {m : PTm 1} {a R : ZB} {u : PTm 2} {H : ZT 1}
    (h : indexed Γ m ⊢[PRAAx] bound s.index (realAt a) (row R u) (atIndexZ H)) :
    Γ ⊢[PRAAx] factors s m a R u H := by
  refine .allI (.impI ?_)
  apply paired.mp
  simp only [subst_zle,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,ZB.subst_sum,
    subst_pairT,Syn.subst_var,unshift,unshiftZ]
  have eq := read_row (Δ := indexed Γ m) R u s.w (atIndex s.N) (var 0)
  unfold bound total Scale.index realAt at h
  dsimp only at h
  have times (p q : PTm 1) : atIndex (p*q) = atIndex p * atIndex q :=
    PTm.subst_mul _ _ _
  rw [show Syn.subst coordinates (Syn.subst (fun i => var i.succ) (s.K*s.c)) =
    atIndex (s.K*s.c) from unshift _]
  simp only [times,coordinates,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold indexed coordinates at h eq
  ipra_zle zsl h with -𝔞 (atIndex s.K*atIndex s.U)*ZT.toZ_eq eq

#print axioms index_lt
#print axioms at_index
#print axioms read_row
#print axioms index_column
#print axioms factors_of_indexed

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
