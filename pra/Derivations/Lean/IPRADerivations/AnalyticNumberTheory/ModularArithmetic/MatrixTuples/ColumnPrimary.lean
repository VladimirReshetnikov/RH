import IPRADerivations.Algebra.FiniteFields.Words.PrimaryWeight
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedSimilarity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionFrames

/-! # The primary weight in the single-place group enumeration

The final input to the incidence program stores the lower polynomial
word H. Its group weight pulls back to the same value on every packed
square matrix, including singular matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (groupWord subst_groupWord groupRank field belongs word_rank)
open LeanProofs.IPRA.Algebra.FiniteFields
  (primaryValue subst_primaryValue homDimension subst_homDimension primarySupport_cases
   primary_unit primary_off)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H r S A : PTm n}

def packedWord (p N a : PTm n) := code p N (groupWord p N one a)

def primaryRow (a x : PTm n) :=
  let p := fstT (fstT x)
  let N := sndT (fstT x)
  let d := fstT (sndT x)
  let H := sndT (sndT (sndT x))
  primaryValue p N d H (packedWord p N a)

def primary : ZB :=
  let v := primaryRow (var 0) (var 1)
  ⟨v.pos,v.neg⟩

def primaryHeight : PTm 2 :=
  let p := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  let d := fstT (sndT (var 1))
  let H := sndT (sndT (sndT (var 1)))
  homDimension p N d (packedWord p N (var 0)) H

ipra_subst packedWord [subst_code,subst_groupWord]
ipra_subst primaryRow [subst_primaryValue,subst_packedWord]

theorem primaryHeight_at (p N d S H a : PTm n) :
    Γ ⊢[PRAAx] inst2 primaryHeight a (inputs p N d S H) ≐ homDimension p N d (packedWord p N a) H := by
  unfold inputs
  ipra_eval [primaryHeight,subst_homDimension,subst_packedWord]

private theorem primary_congr {p' N' d' H' : PTm n} (a : PTm n)
    (ep : Γ ⊢[PRAAx] p' ≐ p) (eN : Γ ⊢[PRAAx] N' ≐ N)
    (ed : Γ ⊢[PRAAx] d' ≐ d) (eH : Γ ⊢[PRAAx] H' ≐ H) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p' N' d' H' (packedWord p' N' a))
      (primaryValue p N d H (packedWord p N a)) := by
  ipra_rw [ep,eN,ed,eH] using [ZT.subst_eq,subst_primaryValue,subst_packedWord]
  exact ZT.derive rfl

theorem primary_at (p N d S H a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primary.val a (inputs p N d S H)) (primaryValue p N d H (packedWord p N a)) := by
  change Γ ⊢[PRAAx] ZT.eq ((primaryRow (var 0) (var 1)).subst ![a,inputs p N d S H]) _
  simp only [subst_primaryRow,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold primaryRow inputs
  refine primary_congr a ?_ ?_ ?_ ?_
  · ipra_rw [fst_pair,fst_pair]
  · ipra_rw [fst_pair,snd_pair]
  · ipra_rw [snd_pair,fst_pair]
  · ipra_rw [snd_pair,snd_pair,snd_pair]

theorem primary_rank (d S H : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N one A) :
    Γ ⊢[PRAAx] ZT.eq (primary.val (groupRank p N one A) (inputs p N d S H))
      (primaryValue p N d H (code p N A)) := by
  have a := primary_at (Γ := Γ) p N d S H (groupRank p N one A)
  unfold packedWord at a
  ipra_rw [(word_rank _ _ _ _ hf ha).andE₂] at a using [ZT.subst_eq,subst_primaryValue,subst_code]
  exact a

theorem primary_raw (S : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] lt A (pw (pw p N) N)) :
    Γ ⊢[PRAAx] ZT.eq ((raw primary).val A (rawData p N (inputs p N d S H))) (primaryValue p N d H A) := by
  ipra_cases (eq_or_ne (inst2 keep A (data p N N)) zero) as [bad,ok] with [h,hn,hf,ha]
  · ipra_cases (primarySupport_cases p N N d H A) as [off,on] with [h,hn,bad]
    · apply ZT.derive
      rw [raw_at,ZT.toZ_eq (primary_off off)]
      simp only [ZT.toZ_ofNat,inst2_sgB]
      rw [natEq (sg_of_zero bad)]
      simp
    have e := kept (independent_of_frame (base h) (le_refl _) (primary_unit h hn on))
    exact one_ne_zero _ (e.eqSymm.eqTrans bad)
  have a := primary_rank d S H hf (matrix_belongs hf (of_kept ok))
  ipra_rw [code_matrix hf.andE₁ hf.andE₂.andE₁ ha] at a using [ZT.subst_eq,subst_primaryValue]
  apply ZT.derive
  rw [raw_at,ZT.toZ_eq a]
  simp only [ZT.toZ_ofNat,inst2_sgB]
  rw [natEq (sg_of_ne ok)]
  simp

#print axioms primary_at
#print axioms primary_raw

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
