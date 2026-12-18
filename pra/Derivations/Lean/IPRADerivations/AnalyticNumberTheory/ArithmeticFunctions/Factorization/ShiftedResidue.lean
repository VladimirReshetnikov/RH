import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedDivisors

/-! # Cyclic reflections and residue classes of a divisor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P d F u : PTm n}

theorem modSub_twice (c : PTm n) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (hu : Γ ⊢[PRAAx] lt u P) :
    Γ ⊢[PRAAx] modSub P c (modSub P c u) ≐ u := by
  have e := (congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans (rem_add_modSub hp c u)
  refine (modSub_mod_left hp _ _).eqSymm.eqTrans ?_
  ipra_rw [e.eqSymm] using [subst_modSub]
  exact modSub_add_cancel hp _ _ hu

theorem modSub_residue (c u : PTm n) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (e : Γ ⊢[PRAAx] P ≐ d*F) :
    Γ ⊢[PRAAx] eqb (rem (modSub P c u) F) zero ≐ eqb (rem u F) (rem c F) := by
  have hf := pos_of_eq_mul hp e
  have hf' := e.eqTrans (mul_comm _ _)
  have h : Γ ⊢[PRAAx] rem (u + modSub P c u) F ≐ rem c F :=
    (Division.rem_rem_of_mul hf hp hf').eqSymm.eqTrans
      ((congrAp2 remF (rem_add_modSub hp c u) (.eqRefl _)).eqTrans (Division.rem_rem_of_mul hf hp hf'))
  have z := (congrAp2 remF (add_zero u) (.eqRefl F) (Γ := Γ))
  refine GcdFiber.eqb_iff (.impI ?_) (.impI ?_)
  · refine z.eqSymm.wk.eqTrans (Prf.eqTrans ?_ h.wk)
    exact rem_add_congr hf.wk (.eqRefl _) ((rem_zero _).eqTrans Prf.hyp0.eqSymm)
  exact (rem_cancel_left hf.wk (h.wk.eqTrans (Prf.hyp0.eqSymm.eqTrans z.eqSymm.wk))).eqTrans
    (rem_zero _)

#print axioms modSub_twice
#print axioms modSub_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
