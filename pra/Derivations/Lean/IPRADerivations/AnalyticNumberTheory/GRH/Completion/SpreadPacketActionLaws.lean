import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionTransport

/-! The identity class law and the rule for dividing translates give two-sided permutation data on classes. A second application of the left-inverse rule gives the opposite inverse without assuming any extra group law. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def neutral (r : PTm 2) (C y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ inst2 r (var 0) (pairT zero (Syn.shift y)) ≐ var 0)

def division (r p : PTm 2) (G C g y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶ composes r (Syn.shift C) (Syn.shift g) (var 0)
    (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift y))) (Syn.shift y))

def law (r p q : PTm 2) (G C g y : PTm n) :=
  boundedLeftInverse p q G (pairT g y) ⋏ boundedRange r C (pairT g y) ⋏ division r p G C g y

def laws (r p q : PTm 2) (G C y : PTm n) : Fm PTm n :=
  neutral r C y ⋏ .all (lt (var 0) (Syn.shift G) ⟶
    law r p q (Syn.shift G) (Syn.shift C) (var 0) (Syn.shift y))

ipra_subst neutral [Syn.subst_shift,Syn.shift_subst]
ipra_subst division [Syn.subst_shift,Syn.shift_subst]
ipra_subst law
ipra_subst laws [Syn.subst_shift,Syn.shift_subst]

def inverse (r p : PTm 2) : PTm 2 :=
  inst2 r (var 0) (pairT (inst2 p zero (var 1)) (sndT (var 1)))

theorem inverse_at (r p : PTm 2) (c g y : PTm n) :
    Γ ⊢[PRAAx] inst2 (inverse r p) c (pairT g y) ≐
      inst2 r c (pairT (inst2 p zero (pairT g y)) y) := by
  ipra_eval [inverse,subst_inst2]
  exact congrInst2 r (.eqRefl _) (Common.congrPairT (.eqRefl _) (snd_pair _ _))

theorem law_at (r p q : PTm 2) (G C g y : PTm n)
    (e : Γ ⊢[PRAAx] laws r p q G C y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] law r p q G C g y := by
  have u := e.andE₂
  ipra_elim u at g with [hg] using [subst_law]

theorem division_at (r p : PTm 2) (G C g h y : PTm n)
    (e : Γ ⊢[PRAAx] division r p G C g y) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] composes r C g h (inst2 p h (pairT g y)) y := by
  ipra_elim e at h with [hh] using [division,subst_composes]

theorem neutral_at (r : PTm 2) (C c y : PTm n)
    (e : Γ ⊢[PRAAx] neutral r C y) (hc : Γ ⊢[PRAAx] lt c C) :
    Γ ⊢[PRAAx] inst2 r c (pairT zero y) ≐ c := by
  ipra_elim e at c with [hc] using [neutral]

theorem start (r : PTm 2) (C g y : PTm n)
    (h : Γ ⊢[PRAAx] neutral r C y) (b : Γ ⊢[PRAAx] boundedRange r C (pairT g y)) :
    Γ ⊢[PRAAx] composes r C g g zero y := by
  unfold composes
  ipra_enter [hi] with [h,b] using [subst_neutral,subst_boundedRange]
  exact (neutral_at _ _ _ _ h (range_at _ _ _ _ b hi)).eqSymm

theorem left (r p q : PTm 2) (G C g y : PTm n)
    (e : Γ ⊢[PRAAx] laws r p q G C y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] boundedLeftInverse r (inverse r p) C (pairT g y) := by
  have h := law_at _ _ _ _ _ _ _ e hg
  have z := division_at _ _ _ _ _ zero _ h.andE₂.andE₂ (le_trans (Common.one_le_succ _) hg)
  unfold boundedLeftInverse
  ipra_enter [hi] with [e,h] using [subst_composes,subst_laws,subst_law]
  have a := z.allOpen.wk.impE hi
  simp [Syn.shift,subst_inst2] at a
  exact .andI (range_at _ _ _ _ h.andE₂.andE₁ hi) ((inverse_at r p _ _ _).eqTrans
    (a.eqSymm.eqTrans (neutral_at _ _ _ _ e.andE₁ hi)))

#print axioms inverse_at
#print axioms law_at
#print axioms division_at
#print axioms neutral_at
#print axioms start
#print axioms left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
