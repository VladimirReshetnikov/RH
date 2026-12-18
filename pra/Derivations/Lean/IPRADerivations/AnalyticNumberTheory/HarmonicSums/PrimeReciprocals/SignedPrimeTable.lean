import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmTable
import IPRADerivations.Core.SumTactics

/-! # A finite table of signed prime gains

Store each gain with reversed sign and pad the table with zeroes to a
cutoff covering the denominator. The signed logarithmic sum and the
total exponent mass are independent of the padding.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Signum (sg sg_zero)
open RationalPrimeProductHeight (signedCap)
open TerminalPlaceLog (ready support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (a : ZB) (N i x : PTm n) :=
  let keep := sg (monus N i)
  pairT (keep*inst2 a.neg i x) (keep*inst2 a.pos i x)

def body (a : ZB) : PTm 2 := row a (fstT (var 1)) (var 0) (sndT (var 1))
def table (a : ZB) (N C x : PTm n) := sequence (body a) C (pairT N x)
ipra_subst row [sg]
ipra_subst table

theorem lookup (a : ZB) (N C i x : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] entry (table a N C x) i ≐ row a N i x := by
  refine (sequence_decode (body a) hi).eqTrans ?_
  ipra_congr (row a (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair N x,.eqRefl i,snd_pair N x] using [body,inst2,subst_row]

theorem initial (a : ZB) (N C i x : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] le N C) :
    let e := signedCap (table a N C x) i
    Γ ⊢[PRAAx] e.pos ≐ inst2 a.neg i x ⋏ e.neg ≐ inst2 a.pos i x := by
  intro e
  have bit := Common.sg_of_one_le (Common.one_le_monus_of_lt i N hi)
  have r := lookup a N C i x (le_trans hi h)
  exact .andI (r.fstE.eqTrans ((congrMul bit (.eqRefl _)).eqTrans (one_mul _)))
    (r.sndE.eqTrans ((congrMul bit (.eqRefl _)).eqTrans (one_mul _)))

theorem padding (a : ZB) (N C i x : PTm n) (hi : Γ ⊢[PRAAx] lt i C)
    (h : Γ ⊢[PRAAx] le N i) :
    let e := signedCap (table a N C x) i
    Γ ⊢[PRAAx] e.pos ≐ zero ⋏ e.neg ≐ zero := by
  intro e
  have bit := (Common.congrSg h).eqTrans sg_zero
  have r := lookup a N C i x hi
  exact .andI (r.fstE.eqTrans (mul_eq_zero_of_left bit)) (r.sndE.eqTrans (mul_eq_zero_of_left bit))

theorem horizon (a : ZB) (N C x M L : PTm n) (h : Γ ⊢[PRAAx] le (M*N) L) :
    Γ ⊢[PRAAx] support (table a N C x) C M L := by
  unfold support ready
  ipra_enter [hi,_hp,he] with [h] using [subst_table]
  ipra_scope i sh Δ shifting [N,C,x,M,L]
  ipra_cases (lt_or_le i N') as [below,above] with [hi,h,he]
  · exact le_trans (mul_le_mul_left M' (le_congr (by ipra_ring) (.eqRefl _) below)) h
  · have hz := padding a N' C' i x' hi above
    exact lt_zero_absurd _ (le_congr (.eqRefl _)
      ((congrAdd hz.andE₁ hz.andE₂).eqTrans (zero_add _)) he)

#print axioms initial
#print axioms horizon

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)
open FactorVector (subst_isP)
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalGainFold (weighted)
open TerminalGainTable (table subst_table initial padding)
open TerminalHarmonicProduct (amount mass body body_at)
open TerminalPlaceLog (weight total positive negative subst_up subst_down)
open Valuation (isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
