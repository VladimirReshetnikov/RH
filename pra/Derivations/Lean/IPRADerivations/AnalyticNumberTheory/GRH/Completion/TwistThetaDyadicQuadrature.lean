import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! Harmonic budgets at the actual left endpoints of the theta detector's
uniform grid. At a node (u=(K+i)/(TK)) of spacing (1/(TK)),
the factor (Delta/u) is exactly (1/(K+i)). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDyadicQuadrature

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem left_double (A F : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (S (monus (A*two) one) F) (S (monus A one) F+F) := by
  let P := monus A one
  have atA : Γ ⊢[PRAAx] A ≐ succ P := by ipra_lc natEq (eq_add_of_le hA)
  have twoA : Γ ⊢[PRAAx] A*two ≐ succ (P+A) := by ipra_lc natEq atA
  have endpoint : Γ ⊢[PRAAx] monus (A*two) one ≐ P+A := by ipra_rw [twoA, succ_monus_succ, monus_zero]
  have q : Γ ⊢[PRAAx] le (A*quo F (succ P)) F := by
    ipra_rw [← atA]
    exact Division.mul_quo_le (x := F) atA
  ipra_rw [endpoint]
  exact le_trans (HarmonicUpper.block_up (Γ := Γ) A F P) (add_le_add₂ (le_refl _) q)

private def leftDyadic (A F m : PTm n) : Fm PTm n :=
  le one A ⟶ le (S (monus (A*pw two m) one) F) (S (monus A one) F+m*F)

ipra_subst leftDyadic [subst_ap2]

/-- The rounded harmonic mass in `[A, A * 2^m)` is at most `m * F`.
The endpoints match the left rectangle grid exactly. -/
theorem left_harmonic_dyadic (A F m : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (S (monus (A*pw two m) one) F) (S (monus A one) F+m*F) := by
  suffices h : Γ ⊢[PRAAx] leftDyadic A F m from h.impE hA
  ipra_qfind_at m with (leftDyadic (Syn.shift A) (Syn.shift F) (var 0))
    (by exact ⟨le_QF _ _, le_QF _ _⟩) [subst_leftDyadic]
  · ipra_enter [_positive] using [leftDyadic]
    ipra_rw [pw_zero, Common.mul_one_right]
    ipra_le!
  · ipra_step [ih] using [subst_leftDyadic]
    ipra_enter [positive] with [ih] using [leftDyadic]
    have positiveB := Common.one_le_mul (Syn.shift A) (pw two (var 0)) positive (pw_one_le Common.one_le_two _)
    have oneBand := left_double (Syn.shift A*pw two (var 0)) (Syn.shift F) positiveB
    let Δ := le one (Syn.shift A) :: leftDyadic (Syn.shift A) (Syn.shift F) (var 0) :: Γ.map Fm.shift
    have growth : Δ ⊢[PRAAx] Syn.shift A*pw two (succ (var 0)) ≐ Syn.shift A*pw two (var 0)*two := by
      ipra_rw! [pw_succ]
    ipra_rw [growth]
    have previous := ih.impE positive
    dsimp only [Syn.shift] at oneBand previous ⊢
    ipra_le! with [oneBand, previous]

/-- The uniform-grid shell of (k) doublings at index (g). -/
def shellStart (K k g : PTm n) : PTm n := K*pw two (k*g)

ipra_subst shellStart [subst_ap2]

/-- The rounded harmonic mass of the uniform-grid shell. -/
def shellMass (K k F g : PTm n) : PTm n :=
  monus (S (monus (shellStart K k (succ g)) one) F) (S (monus (shellStart K k g) one) F)

ipra_subst shellMass [subst_ap2]

theorem shell_mass_bound (K k F g : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (shellMass K k F g) (k*F) := by
  let A := shellStart K k g
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hK] using [A, shellStart]
  have growth : Γ ⊢[PRAAx] shellStart K k (succ g) ≐ A*pw two k := by
    unfold A shellStart
    ipra_rw [show Γ ⊢[PRAAx] k*succ g ≐ k*g+k from by ipra_ring, pw_add]
    ipra_ring
  unfold shellMass
  ipra_rw [growth]
  exact Order.monus_le_of_le_add (left_harmonic_dyadic A F k hA)

/-- The dyadic shell gives the exponent-cleared bound on the reciprocal
time at every node in that shell. With (T=W^k), (u=(K+i)/(TK))
and (K 2^{kg} le K+i), this is ((2^g)^k le W^k u). -/
theorem cleared_time_at_node (K k g W i : PTm n)
    (inShell : Γ ⊢[PRAAx] le (shellStart K k g) (K+i)) :
    Γ ⊢[PRAAx] le (pw (pw two g) k*(pw W k*K)) (pw W k*(K+i)) := by
  have shell : Γ ⊢[PRAAx] K*pw (pw two g) k ≐ shellStart K k g := by
    unfold shellStart
    ipra_rw [mul_comm k g, ← pw_pow two g k]
  ipra_rw [← shell] at inShell
  ipra_le! with [mul_le_mul_left (pw W k) inShell]

#print axioms left_harmonic_dyadic
#print axioms shell_mass_bound
#print axioms cleared_time_at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDyadicQuadrature
