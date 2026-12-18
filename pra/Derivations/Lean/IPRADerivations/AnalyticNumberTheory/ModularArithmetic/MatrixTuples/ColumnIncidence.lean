import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSelectedSums
import IPRADerivations.Combinatorics.FrameMoments.Incidence

/-! # Incidence of a weighted family with the bases of a prime-field space

A test g of an independent prefix takes the packed prefix as its index
and the pair of a row and a parameter as input. Lift it to every basis.
The resulting row sums automatically include the completion factors. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular (survivors subst_survivors)
open LeanProofs.IPRA.Combinatorics.FrameMoments (frames subst_frames rowCounts)
open LeanProofs.IPRA.Foundations.NaturalGram (row_at col_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i q j M x y : PTm n}
variable {f : ZB} {t g : PTm 2}

def testData (p N i y : PTm n) := pairT (pairT p N) (pairT i y)

def incident (g : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  inst2 g (basisPrefix (fstT a) (sndT a) (fstT b) (var 1)) (pairT (var 0) (sndT b))

def prefixCounts (f : ZB) (t g : PTm 2) (p N i q j M x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat zero) ⋎
    frameSum g (Syn.shift p) (Syn.shift N) (Syn.shift i) (pairT (var 0) (Syn.shift y)) ≐
      frames (Syn.shift q) (inst2 t (var 0) (Syn.shift x)) (Syn.shift j))

ipra_subst testData
ipra_subst prefixCounts [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZT.subst_ofNat,
  ZB.subst_val,subst_inst2,subst_frameSum,subst_frames]

theorem incident_at (g : PTm 2) (p N i y a b : PTm n) :
    Γ ⊢[PRAAx] inst3 (incident g) a b (testData p N i y) ≐
      inst2 g (basisPrefix p N i b) (pairT a y) := by
  unfold testData
  change Γ ⊢[PRAAx] Syn.subst ![a,b,pairT (pairT p N) (pairT i y)] (incident g) ≐ _
  simp only [incident,subst_inst2,subst_basisPrefix,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inst2,subst_basisPrefix]

theorem incident_column (g : PTm 2) (p N i y a b : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (incident g)) a (pairT b (testData p N i y)) ≐
      inst2 g (basisPrefix p N i b) (pairT a y) :=
  (col_at _ _ _ _).eqTrans (incident_at _ _ _ _ _ _ _)

theorem incident_row (g : PTm 2) (y a : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (incident g))) (survivors p N one) (pairT a (testData p N i y)) ≐
      completionProduct p N i * frameSum g p N i (pairT a y) := by
  refine sum_basis_prefix _ _ _ _ hp hn hi ?_
  ipra_enter [_hb] using [subst_testData,subst_survivors,subst_basisPrefix]
  exact (row_at _ _ _ _).eqTrans (incident_at _ _ _ _ _ _ _)

theorem incidence_counts (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] le i N) (h : Γ ⊢[PRAAx] prefixCounts f t g p N i q j M x y) :
    Γ ⊢[PRAAx] rowCounts f t (incident g) q j M (survivors p N one) (completionProduct p N i)
      x (testData p N i y) := by
  unfold rowCounts
  ipra_enter [ha] with [hp,hn,hi] using [Fermat.subst_prime,subst_survivors,subst_completionProduct,
    subst_frames,subst_testData]
  unfold prefixCounts at h
  ipra_cases (h.allOpen.wk.impE ha) as [off,on] with [hp,hn,hi]
  · exact .orI₁ off
  exact .orI₂ ((incident_row _ _ _ hp hn hi).eqTrans (congrMul (.eqRefl _) on))

#print axioms incident_column
#print axioms incidence_counts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
