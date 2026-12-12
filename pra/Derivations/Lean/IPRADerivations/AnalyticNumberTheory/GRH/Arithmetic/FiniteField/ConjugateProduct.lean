import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Frobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Additive

/-! Evaluate the product of the linear factors over a
Frobenius orbit, using only residue multiplication and
subtraction. A product avoiding all the roots is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factorStep : PTm 7 :=
  mul (var 2) (var 3) (var 4) (var 1)
    (minus (var 2) (var 3) (var 6) (conjugate (var 2) (var 3) (var 4) (var 5) (var 0)))

def product (p d H u x k : PTm n) :=
  app (recDef (one : PTm 5) factorStep) (Fin.cases k (five p d H u x))

theorem subst_product {r : ℕ} (σ : Fin n → PTm r) (p d H u x k : PTm n) :
    Syn.subst σ (product p d H u x k) =
      product (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H)
        (Syn.subst σ u) (Syn.subst σ x) (Syn.subst σ k) := by
  simp only [product,five,subst_counter_app,subst_counter_args]

theorem empty (p d H u x : PTm n) : Γ ⊢[PRAAx] product p d H u x zero ≐ one := by
  simpa [product] using rec_zero (Γ := Γ) (one : PTm 5) factorStep (five p d H u x)

theorem extend (p d H u x k : PTm n) :
    Γ ⊢[PRAAx] product p d H u x (succ k) ≐
      mul p d H (product p d H u x k) (minus p d x (conjugate p d H u k)) := by
  have h := rec_succ (Γ := Γ) (one : PTm 5) factorStep k (five p d H u x)
  simp only [factorStep,subst_mul,subst_minus,subst_conjugate,Syn.subst_var] at h
  exact h

variable {p d H u x : PTm n}

theorem vanishes (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (k : PTm n) : Γ ⊢[PRAAx] product p d H u u (succ k) ≐ zero := by
  ipra_induct k using [subst_product]
  · have c : Γ ⊢[PRAAx] conjugate p d H u zero ≐ u := by
      unfold conjugate
      ipra_rw [pw_zero] using [subst_power]
      exact at_one h hu
    ipra_rw [extend,c,minus_self h,right_zero h] using [subst_mul,subst_minus]
  · ipra_step [ih] with [h] using [subst_valid,subst_product]
    ipra_rw [extend,ih] using [subst_mul]
    exact (comm h _ _).eqTrans (right_zero h _)

def avoids (p d H u x k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    neg (Syn.shift x ≐ conjugate (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift u) (var 0)))

ipra_subst avoids [Syn.subst_shift,Syn.shift_subst]

theorem nonzero (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (k : PTm n) (avoid : Γ ⊢[PRAAx] avoids p d H u x k) :
    Γ ⊢[PRAAx] member p d (product p d H u x k) := by
  ipra_induct_upto k (⟨trivial,trivial,trivial⟩) using [subst_product,subst_member]
  · ipra_rw [empty] using [subst_member]
    exact identity h
  · ipra_step [ih,hi] with [h,hx] using [subst_product,subst_member,subst_valid]
    ipra_rw [extend] using [subst_member]
    exact closed h ih (minus_mem h hx (power_lt h _ _) (avoid.allOpen.wk2.impE hi))

#print axioms extend
#print axioms vanishes
#print axioms nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
