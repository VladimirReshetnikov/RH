import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairDomination
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocatedRows
import IPRADerivations.Foundations.FiniteKeyLookup

/-! # Label pairs of matrix contributions by a key and a weight

Reserve label zero for zero weight. A positive label is the successor
of the first index with the given key at the same output. Hence the
number of slots only depends on the number of terms. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.KeyLabels

open_ipra
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup hit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalMatrixAlgebra (condVal condVal_zero condVal_one subst_condVal)
open PairData (required)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K W : PTm 2} {i j N x : PTm n}

def label (K W : PTm 2) (N x i : PTm n) :=
  condVal (eqb (inst2 W i x) zero) zero (succ (lookup K N x (inst2 K i x)))

ipra_subst label [subst_condVal,subst_eqb,subst_lookup]

def tag (K W : PTm 2) : PTm 2 :=
  let p := sndT (var 1)
  label K W (fstT p) (pairT (fstT (var 1)) (sndT p)) (var 0)

theorem tag_at (K W : PTm 2) (j i N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (tag K W) j (pairT i (pairT N x)) ≐ label K W N (pairT i x) j := by
  ipra_eval [tag,subst_label]

theorem inactive (K : PTm 2) (N : PTm n) (h : Γ ⊢[PRAAx] inst2 W i x ≐ zero) :
    Γ ⊢[PRAAx] label K W N x i ≐ zero := condVal_one (eqb_of_eq h)

theorem live (K : PTm 2) (N : PTm n) (h : Γ ⊢[PRAAx] neg (inst2 W i x ≐ zero)) :
    Γ ⊢[PRAAx] label K W N x i ≐ succ (lookup K N x (inst2 K i x)) :=
  condVal_zero (eqb_of_ne h)

theorem bounded (K W : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (label K W N x i) (succ N) := by
  ipra_rcases eq_or_ne (inst2 W i x) zero as off | on with [hi]
  · ipra_rw [inactive K N off]
    exact Common.one_le_succ _
  ipra_rw [live K N on]
  exact Common.lt_succ_of_le (hit hi (.eqRefl (inst2 K i x))).andE₁

theorem all_labels (K W : PTm 2) (M N x : PTm n) :
    Γ ⊢[PRAAx] allLabels (tag K W) M N (succ N) (pairT N x) := by
  unfold allLabels covers
  ipra_enter [_hi,hj] using [subst_inst2,subst_pairT]
  ipra_rw [tag_at]
  exact bounded _ _ _ hj

theorem mixed (act : Γ ⊢[PRAAx] required true (label K W N x i) (label K W N x j))
    (eq : Γ ⊢[PRAAx] inst2 K i x ≐ inst2 K j x) :
    Γ ⊢[PRAAx] (inst2 W i x ≐ zero ⋎ inst2 W j x ≐ zero) := by
  ipra_rcases eq_or_ne (inst2 W i x) zero as a | a with [act,eq]
  · exact .orI₁ a
  ipra_rcases eq_or_ne (inst2 W j x) zero as b | b with [act,eq,a]
  · exact .orI₂ b
  change _ ⊢[PRAAx] (label K W N x j ≐ zero ⋎ neg (label K W N x i ≐ label K W N x j)) at act
  ipra_rcases act as off | ne with [a,b,eq]
  · exact .botE _ (succ_ne_zero ((live K N b).eqSymm.eqTrans off))
  apply Prf.botE _
  apply ne.impE
  ipra_rw [live K N a,live K N b,eq] using [subst_lookup]

theorem diagonal (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (act : Γ ⊢[PRAAx] required false (label K W N x i) (label K W N x j)) :
    Γ ⊢[PRAAx] neg (inst2 W i x ≐ zero) ⋏ neg (inst2 W j x ≐ zero) ⋏
      (inst2 K i x ≐ inst2 K j x) := by
  have a : Γ ⊢[PRAAx] neg (inst2 W i x ≐ zero) :=
    .impI (act.andE₂.wk.impE (act.andE₁.wk.eqSymm.eqTrans (inactive K N Prf.hyp0)))
  have b : Γ ⊢[PRAAx] neg (inst2 W j x ≐ zero) :=
    .impI (act.andE₂.wk.impE (inactive K N Prf.hyp0))
  have e := succ_inj ((live K N a).eqSymm.eqTrans (act.andE₁.eqTrans (live K N b)))
  have l := (hit hi (.eqRefl (inst2 K i x))).andE₂
  have r := (hit hj (.eqRefl (inst2 K j x))).andE₂
  exact .andI a (.andI b (l.eqSymm.eqTrans ((congrInst2 K e (.eqRefl x)).eqTrans r)))

#print axioms all_labels
#print axioms mixed
#print axioms diagonal

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.KeyLabels
