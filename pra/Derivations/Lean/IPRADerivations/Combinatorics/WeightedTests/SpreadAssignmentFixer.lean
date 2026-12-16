import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerScore
import IPRADerivations.Foundations.RadixInsert

/-! # The simultaneous stabilizer of a partial assignment

Each digit is either vacant or a label for a condition at its place.
Compare the translated labels with their values at the identity.
Vacant places always return zero. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (empty)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V : PTm 2} {s x q f z j : PTm n}

def params (q f z : PTm n) := pairT q (pairT f z)

def action (V : PTm 2) (s j d z : PTm n) :=
  sg d * inst2 V s (pairT j (pairT d z))

def entry (V : PTm 2) (q x s j z : PTm n) := action V s j (digit q x j) z

def data (q x s z : PTm n) := pairT q (pairT x (pairT s z))

ipra_subst params
ipra_subst action [sg]
ipra_subst entry
ipra_subst data

private def mismatch (V : PTm 2) : PTm 2 :=
  let q := fstT (var 1)
  let xs := sndT (var 1)
  let x := fstT xs
  let s := fstT (sndT xs)
  let z := sndT (sndT xs)
  monus one (eqb (entry V q x s (var 0) z) (entry V q x zero (var 0) z))

private theorem mismatch_at (V : PTm 2) (q x s j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (mismatch V) j (data q x s z) ≐
      monus one (eqb (entry V q x s j z) (entry V q x zero j z)) := by
  ipra_eval [mismatch,data,subst_entry,subst_eqb]

private def rejects (V : PTm 2) (q f x s z : PTm n) := ap2 (sumF (mismatch V)) f (data q x s z)

ipra_subst rejects

def fixer (V : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let p := sndT (var 1)
  eqb (rejects V (fstT p) (fstT (sndT p)) x (var 0) (sndT (sndT p))) zero

private theorem fixer_at (V : PTm 2) (q f x s z : PTm n) :
    Γ ⊢[PRAAx] inst2 (fixer V) s (pairT x (params q f z)) ≐ eqb (rejects V q f x s z) zero := by
  ipra_eval [fixer,params,subst_eqb,subst_rejects]

theorem bit (V : PTm 2) (s u : PTm n) :
    Γ ⊢[PRAAx] (inst2 (fixer V) s u ≐ zero) ⋎ (inst2 (fixer V) s u ≐ one) := by
  unfold fixer inst2
  rw [subst_eqb]
  exact Common.eqb_zero_or_one _ _

theorem fixed_at (h : Γ ⊢[PRAAx] inst2 (fixer V) s (pairT x (params q f z)) ≐ one)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] entry V q x s j z ≐ entry V q x zero j z := by
  have e := Common.eq_of_eqb ((fixer_at _ _ _ _ _ _).eqSymm.eqTrans h)
  exact Common.eq_of_eqb_compl_zero ((mismatch_at _ _ _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ e hj))

def fixed (V : PTm 2) (q f x s z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    entry V (Syn.shift q) (Syn.shift x) (Syn.shift s) (var 0) (Syn.shift z) ≐
    entry V (Syn.shift q) (Syn.shift x) zero (var 0) (Syn.shift z))

ipra_subst fixed [Syn.subst_shift,Syn.shift_subst]

theorem fixer_one (h : Γ ⊢[PRAAx] fixed V q f x s z) :
    Γ ⊢[PRAAx] inst2 (fixer V) s (pairT x (params q f z)) ≐ one := by
  refine (fixer_at _ _ _ _ _ _).eqTrans (eqb_of_eq ?_)
  apply sum_zero_of_bounded
  ipra_enter [hj] using [subst_data]
  exact (mismatch_at _ _ _ _ _ _).eqTrans (Common.eqb_compl_zero_of_eq (h.allOpen.wk.impE hj))

theorem empty_fixer (V : PTm 2) (G q f z : PTm n) :
    Γ ⊢[PRAAx] empty (fixer V) G (params q f z) := by
  unfold empty
  ipra_enter [_hs] using [subst_params,subst_inst2,subst_pairT]
  apply fixer_one
  unfold fixed
  ipra_enter [_hj] using [subst_entry]
  unfold entry action
  ipra_rw [Foundations.RadixInsert.digit_zero,sg_zero,zero_mul,zero_mul] using [sg,subst_inst2,subst_pairT]

#print axioms fixed_at
#print axioms empty_fixer

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
