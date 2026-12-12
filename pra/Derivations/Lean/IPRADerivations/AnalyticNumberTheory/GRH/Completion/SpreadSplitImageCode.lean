import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageList

/-! Pack the ranks of one retained element at all places.
The place values depend only on the local list lengths,
so all elements use the same radices. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)
open LeanProofs.IPRA.Foundations.MixedRadix (Pl Cd code_lt decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

def radix (K : PTm 2) : PTm 2 := inst2 (sizes K) (var 0) (sndT (var 1))

def slot (K : PTm 2) : PTm 2 :=
  locate K (sndT (var 1)) (var 0) (fstT (var 1))

def room (K : PTm 2) (s z : PTm n) := ap2 (prodF (sizes K)) s z

def code (K : PTm 2) (s z g : PTm n) :=
  Cd (radix K) (slot K) s (pairT g z)

def fits (K : PTm 2) (s y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    lt (inst2 (slot K) (var 0) (Syn.shift y)) (inst2 (radix K) (var 0) (Syn.shift y)))

ipra_subst room
ipra_subst code [Cd,subst_ap2]
ipra_subst fits [Syn.subst_shift,Syn.shift_subst]

theorem radix_at (K : PTm 2) (z g l : PTm n) :
    Γ ⊢[PRAAx] inst2 (radix K) l (pairT g z) ≐ inst2 (sizes K) l z := by
  change Γ ⊢[PRAAx] Syn.subst ![l,pairT g z] (radix K) ≐ _
  simp only [radix,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (snd_pair _ _)

theorem slot_at (K : PTm 2) (z g l : PTm n) :
    Γ ⊢[PRAAx] inst2 (slot K) l (pairT g z) ≐ locate K z l g := by
  ipra_eval [slot,subst_locate]

theorem place_value (K : PTm 2) (s z g : PTm n) :
    Γ ⊢[PRAAx] Pl (radix K) s (pairT g z) ≐ room K s z := by
  unfold room Pl
  ipra_induct s
  · exact (prod_zero _ _).eqTrans (prod_zero _ _).eqSymm
  · ipra_step [ih]
    exact (prod_succ _ _ _).eqTrans ((congrMul ih (radix_at _ _ _ _)).eqTrans
      (prod_succ _ _ _).eqSymm)

theorem digits_fit (K : PTm 2) (s z g : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (h : Γ ⊢[PRAAx] live K z g) :
    Γ ⊢[PRAAx] fits K s (pairT g z) := by
  unfold fits
  ipra_enter [hl] with [pos,h] using [subst_width,subst_live]
  exact lt_congr (slot_at _ _ _ _).eqSymm (radix_at _ _ _ _).eqSymm
    (covers K _ _ _ pos h).andE₁

theorem code_bound (K : PTm 2) (s z g : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (h : Γ ⊢[PRAAx] live K z g) :
    Γ ⊢[PRAAx] lt (code K s z g) (room K s z) :=
  lt_congr (.eqRefl _) (place_value K s z g) (code_lt _ _ _ _ (digits_fit _ s _ _ pos h))

#print axioms place_value
#print axioms code_bound

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
