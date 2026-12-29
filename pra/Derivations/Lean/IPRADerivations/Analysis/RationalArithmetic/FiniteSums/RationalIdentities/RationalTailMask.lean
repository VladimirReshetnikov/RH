import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumError

/-! # A uniform bound for deleting any subset of a rational tail

A test takes the value one on the prefix. It may discard any
of the later terms. A single nonnegative envelope bounding the
tail controls the error of all such deletions. The envelope may
be zero on the entire prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 925000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra


open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open RationalAbsoluteProduct (abs_congr abs_sub_le)
open RationalArgmin (rationalLE subst_rationalLE eq_le transitive)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalDivision (subtract subst_subtract subtract_zero_right rationalEq_refl
  rationalEq_recode rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalOrderLaws (rationalLE_of_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F E H : PTm 2} {L N x z u i b a e : PTm n}

def tailMask (H : PTm 2) (L N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 H (var 0) (Syn.shift u) ≐ one ⋎
    (le (Syn.shift L) (var 0) ⋏ inst2 H (var 0) (Syn.shift u) ≐ zero))

def tailEnvelope (F E : PTm 2) (L N x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE scalarZero (inst2 E (var 0) (Syn.shift z)) ⋏
    (le (Syn.shift L) (var 0) ⟶ rationalLE (scalarAbs (inst2 F (var 0) (Syn.shift x)))
      (inst2 E (var 0) (Syn.shift z))))

def maskedTerms (F H : PTm 2) : PTm 2 :=
  select (inst2 H (var 0) (sndT (var 1))) scalarZero (inst2 F (var 0) (fstT (var 1)))

def maskedSum (F H : PTm 2) (N x u : PTm n) :=
  sum (maskedTerms F H) N (pairT x u)

ipra_subst tailMask [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst tailEnvelope [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_scalarZero,
  subst_scalarAbs,subst_inst2]
ipra_subst maskedSum [subst_sum,subst_pairT]

theorem maskedTerms_at (F H : PTm 2) (x u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedTerms F H) i (pairT x u) ≐
      select (inst2 H i u) scalarZero (inst2 F i x) := by
  ipra_eval! [maskedTerms,subst_select,subst_scalarZero,subst_inst2]

theorem tailMask.atIndex (h : Γ ⊢[PRAAx] tailMask H L N u) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 H i u ≐ one ⋎ (le L i ⋏ inst2 H i u ≐ zero) := by
  ipra_elim h at i with [hi] using [tailMask,subst_inst2]

theorem tailEnvelope.atIndex (h : Γ ⊢[PRAAx] tailEnvelope F E L N x z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE scalarZero (inst2 E i z) ⋏
      (le L i ⟶ rationalLE (scalarAbs (inst2 F i x)) (inst2 E i z)) := by
  ipra_elim h at i with [hi] using [tailEnvelope,subst_rationalLE,subst_scalarZero,subst_scalarAbs,subst_inst2]

private theorem masked_error
    (h : Γ ⊢[PRAAx] b ≐ one ⋎ (le L i ⋏ b ≐ zero))
    (v : Γ ⊢[PRAAx] rationalLE scalarZero e ⋏ (le L i ⟶ rationalLE (scalarAbs a) e)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract a (select b scalarZero a))) e := by
  ipra_cases h as [on,off] with [v]
  · ipra_rw [select_one _ _ _ on] using [subst_rationalLE,subst_scalarAbs,subst_subtract]
    have s := rationalLE_of_add_nonneg (a := a) v.andE₁ (rationalEq_refl _)
    exact abs_sub_le s s
  ipra_rw [select_zero _ _ _ off.andE₂] using [subst_rationalLE,subst_scalarAbs,subst_subtract]
  refine transitive (eq_le (abs_congr ?_)) (v.andE₂.impE off.andE₁)
  exact rationalEq_trans (rationalEq_of_eq (subtract_zero_right a)) (rationalEq_recode a)

theorem tailEnvelope.error (h : Γ ⊢[PRAAx] tailEnvelope F E L N x z)
    (k : Γ ⊢[PRAAx] tailMask H L N u) :
    Γ ⊢[PRAAx] errorRow F (maskedTerms F H) E N x (pairT x u) z := by
  unfold errorRow
  ipra_enter [hi] with [h,k] using [subst_tailEnvelope,subst_tailMask,subst_rationalLE,
    subst_scalarAbs,subst_subtract,subst_inst2,subst_pairT]
  ipra_rw [maskedTerms_at] using [subst_rationalLE,subst_scalarAbs,subst_subtract]
  exact masked_error (tailMask.atIndex k hi) (tailEnvelope.atIndex h hi)

theorem tailEnvelope.bound (h : Γ ⊢[PRAAx] tailEnvelope F E L N x z)
    (k : Γ ⊢[PRAAx] tailMask H L N u) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (sum F N x) (maskedSum F H N x u))) (sum E N z) :=
  errorRow.bound (tailEnvelope.error h k)

#print axioms maskedTerms_at
#print axioms tailMask.atIndex
#print axioms tailEnvelope.atIndex
#print axioms tailEnvelope.error
#print axioms tailEnvelope.bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
