import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.FiniteSetExponential

/-! # A finite test for labels respected by translations

A table T supplies a map for each row a. Compare the equality
indicator of two labels before and after that map. Summing one
violation bit for each triple checks both preservation and
reflection of equality. No group laws on the table are assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd fst_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg rem_lt'')

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) {N x c a i j : PTm n}

def agreement (N c i j : PTm n) := eqb (dg N i c) (dg N j c)

def agrees (N x c a i j : PTm n) :=
  agreement N c (inst3 T a i x) (inst3 T a j x) ≐ agreement N c i j

def testSlot : PTm 2 :=
  let r : PTm 2 := var 0
  let c : PTm 2 := fstT (var 1)
  let N : PTm 2 := fstT (sndT (var 1))
  let x : PTm 2 := sndT (sndT (var 1))
  let a := quo (quo r N) N
  let i := rem (quo r N) N
  let j := rem r N
  monus one (eqb (agreement N c (inst3 T a i x) (inst3 T a j x)) (agreement N c i j))

def errors (N x c : PTm n) :=
  ap2 (sumF (testSlot T)) (N*N*N) (pairT c (pairT N x))

def row (N x c a i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    agrees T (Syn.shift N) (Syn.shift x) (Syn.shift c) (Syn.shift a) (Syn.shift i) (var 0))

def checkRow (N x c a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    row T (Syn.shift N) (Syn.shift x) (Syn.shift c) (Syn.shift a) (var 0))

def valid (N x c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    checkRow T (Syn.shift N) (Syn.shift x) (Syn.shift c) (var 0))

ipra_subst agreement [dg,subst_eqb]
ipra_subst agrees [subst_agreement,subst_inst3]
ipra_subst errors [subst_ap2,subst_pairT]
ipra_subst row [subst_agrees]
ipra_subst checkRow [subst_row]
ipra_subst valid [subst_checkRow]

theorem valid_at (h : Γ ⊢[PRAAx] valid T N x c) (ha : Γ ⊢[PRAAx] lt a N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] agrees T N x c a i j := by
  ipra_elim h at a with [ha] using [valid,subst_checkRow]
    at i with [hi] using [checkRow,subst_row] at j with [hj] using [row,subst_agrees]

private theorem slot_at (N x c r : PTm n) :
    let a := quo (quo r N) N
    let i := rem (quo r N) N
    let j := rem r N
    Γ ⊢[PRAAx] inst2 (testSlot T) r (pairT c (pairT N x)) ≐
      monus one (eqb (agreement N c (inst3 T a i x) (inst3 T a j x)) (agreement N c i j)) := by
  intro a i j
  ipra_eval! [testSlot,subst_agreement,subst_eqb,subst_inst3]

theorem errors_of_valid (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] valid T N x c) :
    Γ ⊢[PRAAx] errors T N x c ≐ zero := by
  refine sum_zero_of_bounded (testSlot T) _ _ ?_
  ipra_enter [hr] with [hN,h] using [subst_valid,subst_pairT]
  have pos := Common.pos_of_one_le hN
  have outer := fst_lt pos hr
  refine (slot_at T _ _ _ _).eqTrans (Common.eqb_compl_zero_of_eq ?_)
  exact valid_at T h (fst_lt pos outer) (rem_lt'' pos _) (rem_lt'' pos _)

theorem valid_of_errors (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] errors T N x c ≐ zero) :
    Γ ⊢[PRAAx] valid T N x c := by
  unfold valid
  ipra_enter [ha] with [hN,h] using [subst_errors]
  unfold checkRow
  ipra_enter [hi] with [hN,h,ha] using [subst_errors]
  unfold row
  ipra_enter [hj] with [hN,h,ha,hi] using [subst_errors]
  have pos := Common.pos_of_one_le hN
  have atSlot := sum_zero_elim (testSlot T) h (pair_lt (pair_lt ha hi) hj)
  have e := Common.eq_of_eqb_compl_zero ((slot_at T _ _ _ _).eqSymm.eqTrans atSlot)
  unfold agrees
  ipra_rw [pair_fst pos hj,pair_snd pos hj,pair_fst pos hi,pair_snd pos hi] at e
    using [subst_agreement,subst_inst3]
  exact e

#print axioms valid_at
#print axioms errors_of_valid
#print axioms valid_of_errors

end LeanProofs.IPRA.Combinatorics.TranslationLabels
