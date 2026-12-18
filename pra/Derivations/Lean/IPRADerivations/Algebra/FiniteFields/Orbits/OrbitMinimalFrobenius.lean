import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalUnique
import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitCycleEvaluation

/-! # Minimal polynomials classify Frobenius orbits

Frobenius preserves the set of vanishing words, hence the least one.
Conversely, the polynomial is the product of the conjugate factors,
so a point avoiding all of them cannot have the same polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open OrbitRead (scan subst_scan scan_lt evaluateWord subst_evaluateWord)
open Monic (cycleWord subst_cycleWord)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x y e w u : PTm n}

theorem scan_conjugate (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (u j L k : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (scan p d H x u L k) j ≐
      scan p d H (conjugate p d H x j) u L k := by
  ipra_induct k using [subst_scan,subst_conjugate]
  · ipra_rw [OrbitRead.start,OrbitRead.start] using [subst_conjugate]
    exact Annihilator.iterate_const h (pos h) _
  · ipra_step [ih] with [h,hx] using [subst_valid,subst_scan,subst_conjugate]
    ipra_rw [OrbitRead.next_digit,OrbitRead.next_digit] using [subst_conjugate]
    have t := coef_lt (Syn.shift p) (Syn.shift u) (monus (Syn.shift L) (succ (var 0))) (pos h)
    refine (Annihilator.iterate_add h (bound h _ _) (lt_of_lt_of_le t (le_base_pw h.andE₂.andE₁)) _).eqTrans ?_
    refine congr_plus _ _ ?_ (Annihilator.iterate_const h t _)
    unfold conjugate at ih ⊢
    refine (power_product h (scan_lt h _ _ _ _) hx _).eqTrans ?_
    ipra_rw [ih] using [subst_mul]

theorem root_conjugate (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hz : Γ ⊢[PRAAx] evaluateWord p d H x u ≐ zero) (j : PTm n) :
    Γ ⊢[PRAAx] evaluateWord p d H (conjugate p d H x j) u ≐ zero := by
  refine (scan_conjugate h hx u j (succ d) (succ d)).eqSymm.eqTrans ?_
  unfold evaluateWord at hz
  ipra_rw [hz,Annihilator.iterate_const h (pos h)] using [subst_conjugate]

theorem first_conjugate (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (j : PTm n) :
    Γ ⊢[PRAAx] first p d H (conjugate p d H x j) ≐ first p d H x := by
  have a := chosen h hx
  have b := chosen h (power_lt h x (pw p j))
  apply le_antisymm
  · have z := root_conjugate h hx a.andE₂ j
    ipra_cases (lt_or_le (first p d H x) (first p d H (conjugate p d H x j))) as [small,ok]
      with [a,z]
    · exact .botE _ (a.andE₁.andE₂.impE (shorter small z))
    · exact ok
  ipra_cases (lt_or_le (first p d H (conjugate p d H x j)) (first p d H x)) as [small,ok]
    with [h,hx,b]
  · let u := first p d H (conjugate p d H x j)
    ipra_cases (eq_or_ne (evaluateWord p d H x u) zero) as [z,nz] with [h,hx,b,small]
    · exact .botE _ (b.andE₁.andE₂.impE (shorter small z))
    have m := power_mem h (.andI (OrbitRead.eval_lt h _ _) nz) (pw p j)
    exact .botE _ (m.andE₂.impE
      ((scan_conjugate h hx u j (succ d) (succ d)).eqTrans b.andE₂))
  · exact ok

theorem labels_conjugate (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (j : PTm n) :
    let y := conjugate p d H x j
    Γ ⊢[PRAAx] degree p d H x ≐ degree p d H y ⋏ lower p d H x ≐ lower p d H y := by
  intro y
  have eq : Γ ⊢[PRAAx] first p d H y ≐ first p d H x := first_conjugate h hx j
  have a : Γ ⊢[PRAAx] degree p d H x ≐ degree p d H y := by
    unfold degree
    ipra_rw [eq] using [sdeg,subst_wdeg]
  have b := minimal h hx
  have c := minimal h (show Γ ⊢[PRAAx] lt y (pw p d) from power_lt h _ _)
  ipra_rw [a.eqSymm] at c using [subst_relation]
  exact .andI a (unique c b.andE₂.andE₂.andE₂.andE₂.andE₁
    (root_conjugate h hx b.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ j)).eqSymm

theorem canonical (h : Γ ⊢[PRAAx] relation p d H x e w) :
    Γ ⊢[PRAAx] w ≐ cycleWord p d H x e := by
  ipra_obtain ⟨f,hx,he,ed,_,_,_⟩ := h
  refine unique h (Monic.cycle_lt f hx he (period h))
    ((OrbitRead.eval_cycle f hx he (period h) ed hx).eqTrans ?_)
  have z := vanishes f hx (pred e)
  ipra_rw [(Common.pos_of_one_le he).eqSymm] at z using [subst_product]
  exact z

theorem same_relation (h : Γ ⊢[PRAAx] relation p d H x e w)
    (k : Γ ⊢[PRAAx] relation p d H y e w) :
    Γ ⊢[PRAAx] neg (avoids p d H x y e) := by
  ipra_obtain ⟨f,hx,he,ed,_,_,_⟩ := h
  have hy := k.andE₂.andE₁
  have z := k.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  ipra_rw [canonical h,OrbitRead.eval_cycle f hx he (period h) ed hy] at z using
    [subst_fullWord,subst_evaluateWord]
  exact .impI ((nonzero f.wk hy.wk e .hyp0).andE₂.impE z.wk)

#print axioms labels_conjugate
#print axioms same_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
