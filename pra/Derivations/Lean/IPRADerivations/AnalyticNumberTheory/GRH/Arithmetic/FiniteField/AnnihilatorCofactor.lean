import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorNonzero

/-! Omit factor i+1 and accumulate the t subsequent factors.
This provides a literal cofactor in the original quotient
for every positive index in the sieve. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def startValue : PTm 4 := sieve (var 0) (var 1) (var 2) (var 3)
private def extendValue : PTm 6 :=
  mul (var 2) (var 3) (var 4) (var 1)
    (binomial (var 2) (size (var 2) (succ (succ (var 5) + var 0))))

def cofactor (p m H i t : PTm n) :=
  app (recDef startValue extendValue) (Fin.cases t (four p m H i))

theorem subst_cofactor {r : ℕ} (σ : Fin n → PTm r) (p m H i t : PTm n) :
    Syn.subst σ (cofactor p m H i t) =
      cofactor (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ t) := by
  simp only [cofactor,four,three,subst_counter_app,subst_counter_args]

theorem cofactor_zero (p m H i : PTm n) :
    Γ ⊢[PRAAx] cofactor p m H i zero ≐ sieve p m H i := by
  have u := rec_zero (Γ := Γ) startValue extendValue (four p m H i)
  simp only [startValue,subst_sieve,Syn.subst_var] at u
  exact u

theorem cofactor_next (p m H i t : PTm n) :
    Γ ⊢[PRAAx] cofactor p m H i (succ t) ≐
      mul p m H (cofactor p m H i t) (binomial p (size p (succ (succ i+t)))) := by
  have u := rec_succ (Γ := Γ) startValue extendValue t (four p m H i)
  simp only [extendValue,subst_mul,subst_binomial,subst_size,ConciseIPRA.PTm.subst_succ,
    PTm.subst_add,Syn.subst_var] at u
  exact u

variable {p m H i j t : PTm n}

theorem cofactor_lt (h : Γ ⊢[PRAAx] ring p m H)
    (hi : Γ ⊢[PRAAx] le (size p (succ i)) m) (t : PTm n) :
    Γ ⊢[PRAAx] lt (cofactor p m H i t) (pw p m) := by
  ipra_cases (zero_or_succ t) as [z,s] with [h,hi]
  · ipra_rw [z,cofactor_zero] using [subst_cofactor]
    exact (sieve_member h hi).andE₁
  · ipra_rw [s,cofactor_next] using [subst_cofactor]
    exact act_lt h _ _

theorem binomial_lt (h : Γ ⊢[PRAAx] ring p m H) (hj : Γ ⊢[PRAAx] le one j)
    (fit : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] lt (binomial p j) (pw p m) :=
  full_lt_width h.andE₁ (lt_of_lt_of_le (pred_word_lt (positive h)) (le_base_pw hj)) fit

#print axioms cofactor_next
#print axioms cofactor_lt
#print axioms binomial_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
