import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction

/-! The level test reserves the first parameter for the projection.
Read the group from the input of the matrix program instead and
preserve the same permutation on survivor indices. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadClassPairing (central fixed subst_fixed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (p N s u : PTm n) := pairT (parameters p N s) u

def forLevel (P : PTm 2) : PTm 2 :=
  let y := sndT (sndT (var 1))
  inst2 P (var 0) (pairT (fstT (var 1)) (pairT (fstT (sndT y)) y))

ipra_subst input

theorem level_at (P : PTm 2) (p N s g i x d u : PTm n) :
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] inst2 (forLevel P) i (pairT g (pairT x y)) ≐
      inst2 P i (pairT g (pairT (parameters p N s) y)) := by
  intro y
  unfold y input
  ipra_eval [forLevel,subst_inst2]
  refine congrInst2 P (.eqRefl _) ?_
  ipra_pair_simp

theorem realize_level (P : PTm 2) (p N s g x d u a b : PTm n)
    (h : Γ ⊢[PRAAx] realizes P p N s a b
      (pairT g (pairT (parameters p N s) (pairT d (input p N s u))))) :
    Γ ⊢[PRAAx] realizes (forLevel P) p N s a b (pairT g (pairT x (pairT d (input p N s u)))) := by
  unfold realizes
  ipra_enter [] with [h] using [subst_transportIndex,subst_realizes,subst_parameters,subst_input]
  exact (level_at _ _ _ _ _ _ _ _ _).eqTrans (run _ _ _ _ _ _ _ _ h)

theorem level_perm (p N s g x d u : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] contract (forLevel conjugate) (forLevel reverseConjugate) (survivors p N s)
      (pairT g (pairT x (pairT d (input p N s u)))) := by
  have h := survivor_belongs _ _ _ _ f hg
  have k := inverse_belongs _ _ _ _ f h
  have l := left_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₁ h.andE₂
  have r := right_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₂
  exact permutation_of_pair _ _ _ _ _ _ _ _ _ _ f h k k h l l r r
    (realize_level _ _ _ _ _ _ _ _ _ _ (conjugate_program _ _ _ _ _))
    (realize_level _ _ _ _ _ _ _ _ _ _ (reverse_program _ _ _ _ _))

theorem level_central (X : PTm 2) (p N s x d u : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (survivors p N s)) ⟶
      fixed X (forLevel conjugate) (Syn.shift (survivors p N s)) (var 0) (Syn.shift x)
        (Syn.shift (pairT d (input p N s u))))) :
    let G := survivors p N s
    Γ ⊢[PRAAx] central X (forLevel conjugate) (forLevel reverseConjugate) G G x (pairT d (input p N s u)) := by
  intro G
  unfold G central
  ipra_enter [hg] with [f] using [subst_contract,subst_fixed,subst_field,subst_survivors,subst_input]
  have q := h.allOpen
  simp only [Syn.shift,subst_survivors,subst_pairT,subst_input] at q
  exact .andI (level_perm _ _ _ _ _ _ _ f hg) (q.wk.impE hg)

#print axioms level_at
#print axioms level_perm
#print axioms level_central

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
