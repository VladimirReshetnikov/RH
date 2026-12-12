import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorUpper

/-! Multiply X^(p^j−1)−1 for j = 1,…,k in the original
quotient. At each stage the product still fits strictly below
the next exponent p^(k+1)−1, even in characteristic two. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binomial (p j : PTm n) := fullWord p j (monus p one)

private def step : PTm 5 :=
  mul (var 2) (var 3) (var 4) (var 1) (binomial (var 2) (size (var 2) (succ (var 0))))

def sieve (p m H k : PTm n) :=
  app (recDef (one : PTm 3) step) (Fin.cases k (three p m H))

ipra_subst binomial [subst_fullWord]
theorem subst_sieve {r : ℕ} (σ : Fin n → PTm r) (p m H k : PTm n) :
    Syn.subst σ (sieve p m H k) = sieve (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ H) (Syn.subst σ k) := by
  simp only [sieve,three,subst_counter_app,subst_counter_args]

theorem sieve_zero (p m H : PTm n) : Γ ⊢[PRAAx] sieve p m H zero ≐ one := by
  simpa [sieve] using rec_zero (Γ := Γ) (one : PTm 3) step (three p m H)

theorem sieve_next (p m H k : PTm n) :
    Γ ⊢[PRAAx] sieve p m H (succ k) ≐ mul p m H (sieve p m H k) (binomial p (size p (succ k))) := by
  have a := rec_succ (Γ := Γ) (one : PTm 3) step k (three p m H)
  simp only [step,subst_mul,subst_binomial,subst_size,ConciseIPRA.PTm.subst_succ,Syn.subst_var] at a
  exact a

variable {p m H j : PTm n}

theorem growth (hp : Γ ⊢[PRAAx] le two p) (j : PTm n) :
    Γ ⊢[PRAAx] le (size p j + succ (size p j)) (size p (succ j)) := by
  have u := le_trans Common.one_le_two hp
  have a := Common.mul_le_mul (le_refl (pw p j)) hp
  have b := le_congr (.eqRefl _) (pw_succ p j).eqSymm a
  ipra_le! with [size_eq u j,size_eq u (succ j),b]

theorem size_positive (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] le one (size p j) :=
  Common.one_le_monus_of_lt _ _ (lt_of_lt_of_le hp (le_base_pw hj))

theorem size_mono (hp : Γ ⊢[PRAAx] le two p) {i : PTm n} (ij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (size p i) (size p j) :=
  Order.le_of_lt_succ (le_congr (size_eq (le_trans Common.one_le_two hp) i)
    (size_eq (le_trans Common.one_le_two hp) j) (pw_le_pw_exp (le_trans Common.one_le_two hp) ij))

#print axioms sieve_next
#print axioms growth
#print axioms size_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
