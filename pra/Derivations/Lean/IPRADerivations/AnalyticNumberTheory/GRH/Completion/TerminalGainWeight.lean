import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainTable
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainFold

/-! Read the sign-reversed prime table as a weighted gain sum over
the original range. Both the harmonic weight and the unsigned total
are independent of the padding up to the norm cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)
open Harmonic (S)
open FactorVector (subst_isP)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainFold (weighted)
open TerminalGainTable (table subst_table initial padding)
open TerminalHarmonicProduct (amount mass body body_at)
open TerminalPlaceLog (weight total positive negative subst_up subst_down)
open Valuation (isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask : PTm 2 := isP (var 0)
def log (M L i : PTm n) := isP i*logNum M (fact L) i
ipra_subst log [subst_isP,logNum,S]

def reads (w : PTm 2) (M L N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ inst2 w (var 0) (Syn.shift x) ≐ log (Syn.shift M) (Syn.shift L) (var 0))

def column (M L : PTm 1) : PTm 2 := log (scalarAt M (var 1)) (scalarAt L (var 1)) (var 0)

theorem column_reads (M L : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] reads (column M L) (scalarAt M x) (scalarAt L x) N x := by
  unfold reads
  ipra_enter [_hi] using [subst_scalarAt]
  simp only [column,inst2,subst_log,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

def profile (e f : PTm 2) (N C y x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    inst2 e (var 0) (Syn.shift y) ≐ isP (var 0)*inst2 f (var 0) (Syn.shift x)) ⋏
  .all (lt (var 0) (monus (Syn.shift C) (Syn.shift N)) ⟶
    inst2 e (Syn.shift N+var 0) (Syn.shift y) ≐ zero)

theorem rows (a : ZB) (N C x : PTm n) (h : Γ ⊢[PRAAx] le N C) :
    let T := table a N C x
    Γ ⊢[PRAAx] profile positive a.neg N C T x ⋏ profile negative a.pos N C T x := by
  intro T
  unfold profile
  ipra_split!
  all_goals
    ipra_enter [hi] with [h] using [T,subst_table]
    ipra_scope i sh Δ shifting [N,C,x]
  · simp only [positive,inst2,subst_up,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul (.eqRefl _) (initial a N' C' i x' hi h).andE₁
  · have hj : Δ ⊢[PRAAx] lt (N'+i) C' :=
      le_congr (add_succ N' i) (eq_add_of_le h).eqSymm (add_le_add_left N' hi)
    simp only [positive,inst2,subst_up,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact mul_eq_zero_of_right (padding a N' C' _ x' hj (le_add_right _ _)).andE₁
  · simp only [negative,inst2,subst_down,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul (.eqRefl _) (initial a N' C' i x' hi h).andE₂
  · have hj : Δ ⊢[PRAAx] lt (N'+i) C' :=
      le_congr (add_succ N' i) (eq_add_of_le h).eqSymm (add_le_add_left N' hi)
    simp only [negative,inst2,subst_down,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact mul_eq_zero_of_right (padding a N' C' _ x' hj (le_add_right _ _)).andE₂

private theorem mass_of_profile (e f : PTm 2) (N C y x : PTm n) (h : Γ ⊢[PRAAx] le N C)
    (r : Γ ⊢[PRAAx] profile e f N C y x) :
    Γ ⊢[PRAAx] mass e C y ≐ ap2 (sumF (f*mask)) N x := by
  have cut : Γ ⊢[PRAAx] ap2 (sumF e) C y ≐ ap2 (sumF e) N y := by
    ipra_sum_cut from h [hi]
    exact r.andE₂.allOpen.wk.impE hi
  refine cut.eqTrans ?_
  ipra_sum_congr [hi]
  refine (r.andE₁.allOpen.wk.impE hi).eqTrans ?_
  rw [inst2_mul]
  simp only [mask,inst2,subst_isP,Syn.subst_var,Matrix.cons_val_zero]
  exact mul_comm _ _

private theorem amount_of_profile (e f w : PTm 2) (N C y x M L : PTm n)
    (h : Γ ⊢[PRAAx] le N C) (r : Γ ⊢[PRAAx] profile e f N C y x)
    (logs : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] amount e M L C y ≐ ap2 (sumF (f*w)) N x := by
  have cut : Γ ⊢[PRAAx] amount e M L C y ≐ amount e M L N y := by
    unfold amount
    ipra_sum_cut from h [hi]
    exact (body_at e _ _ _ _).eqTrans (mul_eq_zero_of_left (r.andE₂.allOpen.wk.impE hi))
  refine cut.eqTrans ?_
  unfold amount
  ipra_sum_congr [hi]
  rw [inst2_mul]
  refine (body_at e _ _ _ _).eqTrans (Prf.eqTrans
    (congrMul (r.andE₁.allOpen.wk.impE hi) (.eqRefl _))
    (Prf.eqTrans ?_ (congrMul (.eqRefl _) (logs.allOpen.wk.impE hi).eqSymm)))
  unfold log Syn.shift
  ipra_ring

def size (a : ZB) (N x : PTm n) :=
  ((weighted a mask).sum N x).neg + ((weighted a mask).sum N x).pos

theorem mass_eq (a : ZB) (N C x : PTm n) (h : Γ ⊢[PRAAx] le N C) :
    Γ ⊢[PRAAx] total (table a N C x) C ≐ size a N x := by
  have r := rows a N C x h
  exact congrAdd (mass_of_profile _ _ _ _ _ _ h r.andE₁) (mass_of_profile _ _ _ _ _ _ h r.andE₂)

theorem weight_eq (a : ZB) (w : PTm 2) (N C x M L : PTm n)
    (h : Γ ⊢[PRAAx] le N C) (logs : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] ZT.eq (weight (table a N C x) C M L) (-(weighted a w).sum N x) := by
  have r := rows a N C x h
  have up := amount_of_profile _ _ _ _ _ _ _ _ _ h r.andE₁ logs
  have down := amount_of_profile _ _ _ _ _ _ _ _ _ h r.andE₂ logs
  apply ZT.derive
  rw [ZT.toZ_neg]
  simp only [weight,weighted,ZB.sum,ZT.toZ,natEq up,natEq down]
  ring

#print axioms mass_eq
#print axioms weight_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight
