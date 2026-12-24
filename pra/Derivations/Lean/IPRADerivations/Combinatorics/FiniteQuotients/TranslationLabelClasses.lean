import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelTest
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.BoundedClassKeys

/-! # A common refinement of all admissible labelings

The keys are the digits of all labelings passing the translation
test. A failing code contributes the constant key zero. Thus the
common refinement is defined for every table. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Probability.ProductPower (dg)
open BoundedClasses (keys keys_laws key_eq keys_of_all laws size index_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) {N x c a i j : PTm n}

def label : PTm 3 :=
  let N : PTm 3 := fstT (var 2)
  let x : PTm 3 := sndT (var 2)
  eqb (errors T N x (var 1)) zero*dg N (var 0) (var 1)

def tableData (N x : PTm n) := pairT (pw N N) (pairT N x)

def order (N x : PTm n) := size (keys (label T)) N (tableData N x)

ipra_subst tableData
ipra_subst order [BoundedClasses.subst_size,subst_tableData]

theorem label_at (N x i c : PTm n) :
    Γ ⊢[PRAAx] inst3 (label T) i c (pairT N x) ≐ eqb (errors T N x c) zero*dg N i c := by
  ipra_eval! [label,dg,subst_errors,subst_eqb]

theorem table_laws (N x : PTm n) :
    Γ ⊢[PRAAx] laws (keys (label T)) N (tableData N x) :=
  keys_laws (label T) N (pw N N) (pairT N x)

theorem order_bounds (x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (order T N x) ⋏ le (order T N x) N := by
  have h := (index_spec (i := zero) (table_laws T N x) hN).andE₂
  exact .andI (le_trans (Common.one_le_succ _) h)
    (FilteredEnumerationCode.count_le _ _ _)

theorem label_read (i : PTm n) (h : Γ ⊢[PRAAx] errors T N x c ≐ zero) :
    Γ ⊢[PRAAx] inst3 (label T) i c (pairT N x) ≐ dg N i c :=
  (label_at T _ _ _ _).eqTrans (mul_eq_of_left_one (eqb_of_eq h))

theorem digits_of_keys (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] valid T N x c) (hc : Γ ⊢[PRAAx] lt c (pw N N))
    (same : Γ ⊢[PRAAx] inst3 (keys (label T)) i j (tableData N x) ≐ zero) :
    Γ ⊢[PRAAx] dg N i c ≐ dg N j c := by
  have e := errors_of_valid T hN h
  exact (label_read T i e).eqSymm.eqTrans ((key_eq (label T) same hc).eqTrans (label_read T j e))

private theorem label_reflects (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt a N) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (same : Γ ⊢[PRAAx] inst3 (label T) (inst3 T a i x) c (pairT N x) ≐
      inst3 (label T) (inst3 T a j x) c (pairT N x)) :
    Γ ⊢[PRAAx] inst3 (label T) i c (pairT N x) ≐ inst3 (label T) j c (pairT N x) := by
  ipra_rcases eq_or_ne (errors T N x c) zero as ok | bad with [hN,ha,hi,hj,same]
  · have e := (label_read T _ ok).eqSymm.eqTrans (same.eqTrans (label_read T _ ok))
    have read := valid_at T (valid_of_errors T hN ok) ha hi hj
    have back := Common.eq_of_eqb (read.eqSymm.eqTrans (eqb_of_eq e))
    exact (label_read T _ ok).eqTrans (back.eqTrans (label_read T _ ok).eqSymm)
  · have e := eqb_of_ne bad
    exact ((label_at T _ _ _ _).eqTrans (mul_eq_zero_of_left e)).eqTrans
      ((label_at T _ _ _ _).eqTrans (mul_eq_zero_of_left e)).eqSymm

/-- Equality of classes after any one translation implies equality
before that translation. No associativity is needed. -/
theorem reflects (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (same : Γ ⊢[PRAAx] inst3 (keys (label T)) (inst3 T a i x) (inst3 T a j x)
      (tableData N x) ≐ zero) :
    Γ ⊢[PRAAx] inst3 (keys (label T)) i j (tableData N x) ≐ zero := by
  unfold tableData at same ⊢
  apply keys_of_all
  ipra_enter [hc] with [hN,ha,hi,hj,same] using [subst_pairT,subst_inst3]
  exact label_reflects T hN ha hi hj (key_eq (label T) same hc)

#print axioms table_laws
#print axioms order_bounds
#print axioms digits_of_keys
#print axioms reflects

end LeanProofs.IPRA.Combinatorics.TranslationLabels
