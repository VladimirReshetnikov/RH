import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitWordEvaluation
import IPRADerivations.Algebra.FiniteFields.Monic.MonicCompare

/-! # Finding a minimal polynomial relation in a finite field

Searching nonzero coefficient words in numerical order minimizes
degree first. The full Frobenius product witnesses that the search
succeeds, including for elements lying in smaller subfields. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open OrbitRead (evaluateWord subst_evaluateWord)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_intro ex_elim ex_least)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x u : PTm n}

def trial : PTm 2 :=
  let p := fstT (var 1)
  let d := fstT (sndT (var 1))
  let H := fstT (sndT (sndT (var 1)))
  let x := sndT (sndT (sndT (var 1)))
  var 0 * eqb (evaluateWord p d H x (var 0)) zero

def first (p d H x : PTm n) := wit trial (pw p (succ d)) (args p d H x)
ipra_subst first [wit]

theorem trial_at (p d H x u : PTm n) :
    Γ ⊢[PRAAx] inst2 trial u (args p d H x) ≐ u * eqb (evaluateWord p d H x u) zero := by
  unfold args
  ipra_eval [trial,subst_evaluateWord]

theorem accepted (hu : Γ ⊢[PRAAx] neg (u ≐ zero))
    (hz : Γ ⊢[PRAAx] evaluateWord p d H x u ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 trial u (args p d H x) ≐ zero) := by
  have r := (trial_at p d H x u).eqTrans
    ((congrMul (.eqRefl _) (eqb_of_eq hz)).eqTrans (Common.mul_one_right _))
  exact .impI (hu.wk.impE (r.wk.eqSymm.eqTrans .hyp0))

theorem shorter (hu : Γ ⊢[PRAAx] lt u (first p d H x))
    (hz : Γ ⊢[PRAAx] evaluateWord p d H x u ≐ zero) :
    Γ ⊢[PRAAx] u ≐ zero := by
  ipra_cases (eq_or_ne u zero) as [z,nz] with [hu,hz]
  · exact z
  · exact .botE _ ((accepted nz hz).impE (ex_least trial hu))

theorem witness (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] exB trial (pw p (succ d)) (args p d H x) ≐ one := by
  have f := Monic.encode_lt h hx
  have z := (OrbitRead.monic h x f (le_refl d)).eqTrans (Monic.evaluate_product h hx hx)
  have v := vanishes h hx (pred d)
  ipra_rw [(Common.pos_of_one_le h.andE₂.andE₁).eqSymm] at v using [subst_product]
  exact ex_intro _ (accepted (Annihilator.monic_ne (pos h) _ _) (z.eqTrans v)) (full_lt (base h) f)

theorem chosen (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    let f := first p d H x
    Γ ⊢[PRAAx] member p (succ d) f ⋏ evaluateWord p d H x f ≐ zero := by
  intro f
  ipra_obtain ⟨hf,yes⟩ := ex_elim _ (witness h hx)
  have e := trial_at (Γ := Γ) p d H x f
  have u := Prf.impI (yes.wk.impE (e.wk.eqTrans .hyp0))
  exact .andI (.andI hf (.impI (u.wk.impE ((congrMul .hyp0 (.eqRefl _)).eqTrans (zero_mul _)))))
    (eq_of_eqb_ne_zero (.impI (u.wk.impE ((congrMul (.eqRefl _) .hyp0).eqTrans (mul_zero _)))))

#print axioms chosen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
