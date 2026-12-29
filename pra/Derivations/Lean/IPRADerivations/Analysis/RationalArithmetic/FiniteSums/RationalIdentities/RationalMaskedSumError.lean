import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTailMask

/-! # A common mask preserves pointwise error bounds

Discarding a term from both observations makes their difference zero.
Only the selected entries need pointwise comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open RationalAbsoluteProduct (abs_nonnegative abs_sub_le)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalArithmetic (select_one select_zero)
open RationalDivision (subtract subst_subtract rationalEq_refl)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalOrderLaws (rationalLE_of_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G E H : PTm 2} {N x y e u : PTm n}

def selectedError (F G E H : PTm 2) (N x y e u : PTm n) :=
  let i := var 0
  let b := inst2 E i (Syn.shift e)
  Fm.all (lt i (Syn.shift N) ⟶ rationalLE scalarZero b ⋏
    (inst2 H i (Syn.shift u) ≐ one ⟶ rationalLE
      (scalarAbs (subtract (inst2 F i (Syn.shift x)) (inst2 G i (Syn.shift y)))) b))

ipra_subst selectedError [Syn.subst_shift,Syn.shift_subst,subst_rationalLE,subst_scalarZero,
  subst_inst2,subst_scalarAbs,subst_subtract]

theorem errorRow.selected (H : PTm 2) (u : PTm n) (h : Γ ⊢[PRAAx] errorRow F G E N x y e) :
    Γ ⊢[PRAAx] selectedError F G E H N x y e u := by
  unfold selectedError
  ipra_enter [hi] using [subst_rationalLE,subst_scalarZero,subst_inst2,subst_scalarAbs,subst_subtract]
  have r := h.allOpen.wk.impE hi
  exact .andI (transitive (abs_nonnegative _) r) (.impI r.wk)

theorem selectedError.mask (h : Γ ⊢[PRAAx] selectedError F G E H N x y e u)
    (bits : Γ ⊢[PRAAx] tailMask H zero N u) :
    Γ ⊢[PRAAx] errorRow (maskedTerms F H) (maskedTerms G H) E N (pairT x u) (pairT y u) e := by
  unfold errorRow
  ipra_enter [hi] with [bits] using [subst_tailMask,subst_rationalLE,
    subst_scalarAbs,subst_subtract,subst_inst2,subst_pairT]
  ipra_rw [maskedTerms_at,maskedTerms_at] using [subst_rationalLE,subst_scalarAbs,subst_subtract]
  have row := h.allOpen.wk.impE hi
  ipra_cases (tailMask.atIndex bits hi) as [on,off] with [row]
  · ipra_rw [select_one _ _ _ on,select_one _ _ _ on] using
      [subst_rationalLE,subst_scalarAbs,subst_subtract]
    exact row.andE₂.impE on
  · ipra_rw [select_zero _ _ _ off.andE₂,select_zero _ _ _ off.andE₂] using
      [subst_rationalLE,subst_scalarAbs,subst_subtract]
    have s := rationalLE_of_add_nonneg (a := scalarZero) row.andE₁ (rationalEq_refl _)
    exact abs_sub_le s s

theorem selectedError.bound (h : Γ ⊢[PRAAx] selectedError F G E H N x y e u)
    (bits : Γ ⊢[PRAAx] tailMask H zero N u) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (maskedSum F H N x u) (maskedSum G H N y u)))
      (sum E N e) :=
  errorRow.bound (selectedError.mask h bits)

#print axioms errorRow.selected
#print axioms selectedError.mask
#print axioms selectedError.bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
