import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassProjection

/-! Averaging over a finite conjugation action gives a class function.
Permuting the conjugating elements by right multiplication leaves
the mean unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (contract subst_contract permutation_sum)
open SpreadClassPairing (average_at orbit orbit_at liftBody lift_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def key (g i x y : PTm n) := pairT g (pairT i (pairT x y))

def move (p : PTm 2) (a i x y : PTm n) := inst2 p i (pairT a (pairT x y))

def compose (p r : PTm 2) (g i G x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    move p (var 0) (move p (Syn.shift g) (Syn.shift i) (Syn.shift x) (Syn.shift y)) (Syn.shift x) (Syn.shift y) ≐
      move p (inst2 r (var 0) (key (Syn.shift g) (Syn.shift i) (Syn.shift x) (Syn.shift y))) (Syn.shift i) (Syn.shift x) (Syn.shift y))

def translates (p r s : PTm 2) (N g G x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    contract r s (Syn.shift G) (key (Syn.shift g) (var 0) (Syn.shift x) (Syn.shift y)) ⋏
    compose p r (Syn.shift g) (var 0) (Syn.shift G) (Syn.shift x) (Syn.shift y))

def action (p q r s : PTm 2) (N G x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    contract p q (Syn.shift N) (pairT (var 0) (pairT (Syn.shift x) (Syn.shift y))) ⋏
    translates p r s (Syn.shift N) (var 0) (Syn.shift G) (Syn.shift x) (Syn.shift y))

ipra_subst key
ipra_subst move
ipra_subst compose [Syn.subst_shift,Syn.shift_subst]
ipra_subst translates [Syn.subst_shift,Syn.shift_subst]
ipra_subst action [Syn.subst_shift,Syn.shift_subst]

theorem unchanged (Y p r s : PTm 2) (g i G x y : PTm n)
    (perm : Γ ⊢[PRAAx] contract r s G (key g i x y))
    (law : Γ ⊢[PRAAx] compose p r g i G x y) :
    Γ ⊢[PRAAx] column (orbit Y p) (move p g i x y) G (pairT x y) ≐
      column (orbit Y p) i G (pairT x y) := by
  let t := columnBody (orbit Y p)
  unfold contract at perm
  ipra_rcases perm as ⟨f,b,l,h⟩
  have a := permutation_sum (liftBody t) r s G _ f b l h
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (a.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_))
  · ipra_enter [ha] using [subst_move,subst_key]
    ipra_scope j sh Δ shifting [g,i,x,y]
    have e := law.allOpen.wk.impE ha
    let u := pairT x' y'
    let k := inst2 r j (key g' i' x' y')
    have left := (column_entry (Γ := Δ) (orbit Y p) j (move p g' i' x' y') u).eqTrans
      (orbit_at Y p _ _ _ _)
    have right := (lift_at (Γ := Δ) t k g' (pairT i' u)).eqTrans
      ((column_entry _ _ _ _).eqTrans (orbit_at Y p _ _ _ _))
    rw [← GaussianRationalFubini.column_body_at]
    exact left.eqTrans ((congrInst2 Y e (.eqRefl _)).eqTrans right.eqSymm)
  · ipra_enter [ha] using [subst_key]
    rw [← GaussianRationalFubini.column_body_at]
    exact lift_at _ _ _ _

theorem class_function (Y p r s : PTm 2) (N g G x y : PTm n)
    (h : Γ ⊢[PRAAx] translates p r s N g G x y) :
    Γ ⊢[PRAAx] constantOnClasses Y p N g G x y := by
  unfold constantOnClasses
  ipra_enter [hi] using [subst_args]
  have a := h.allOpen.wk.impE hi
  exact (average_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (unchanged Y p r s _ _ _ _ _ a.andE₁ a.andE₂)).eqTrans (average_at _ _ _ _ _).eqSymm)

theorem invariant_of_action (Y p q r s : PTm 2) (N G x y : PTm n)
    (h : Γ ⊢[PRAAx] action p q r s N G x y) :
    Γ ⊢[PRAAx] invariant Y p q N G x y := by
  unfold invariant
  ipra_enter [hg] using [subst_contract,subst_constantOnClasses]
  have a := h.allOpen.wk.impE hg
  exact .andI a.andE₁ (class_function _ _ _ _ _ _ _ _ _ a.andE₂)

#print axioms invariant_of_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
