import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper

/-! A polynomial budget for the harmonic shells in the reciprocal-power
sum. Each shell consists of (A) consecutive doublings. Its harmonic mass
is at most (A) before the dyadic decay is applied. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalShellBudget

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_at_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Lower endpoint (2^{Ah}) of the shell indexed by (h). -/
def shellStart (A h : PTm n) : PTm n := pw two (A*h)

ipra_subst shellStart [subst_ap2]

/-- Harmonic mass on ((2^{Ah},2^{A(h+1)}]) on mesh (F). -/
def shellMass (A F h : PTm n) : PTm n :=
  monus (S (shellStart A (succ h)) F) (S (shellStart A h) F)

ipra_subst shellMass [subst_ap2]

theorem shell_start_succ (A h : PTm n) :
    Γ ⊢[PRAAx] shellStart A (succ h) ≐ shellStart A h * pw two A := by
  unfold shellStart
  exact (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] A*succ h ≐ A*h+A) (.eqRefl two)).eqTrans
    (pw_add two (A*h) A)

theorem shell_mass_le (A F h : PTm n) : Γ ⊢[PRAAx] le (shellMass A F h) (A*F) := by
  have upper := HarmonicUpper.scaled_dyadic (Γ := Γ) (shellStart A h) F A
  exact Order.monus_le_of_le_add
    (le_congr (congrAp2 (sumF hB) (shell_start_succ A h).eqSymm (.eqRefl F))
      (.eqRefl _) upper)

private def weightedStep : PTm 3 :=
  two*var 1 + shellMass (fstT (var 2)) (sndT (var 2)) (var 0)

private def weightedF : PR 2 := rec2 zero weightedStep

/-- At `succ h`, this records the sum of the shell masses for indices
`i ≤ h` with numerator weights `2^(h-i)` over denominator `2^h`. -/
def weighted (A F h : PTm n) : PTm n := ap2 weightedF h (pairT A F)

ipra_subst weighted [subst_ap2]

theorem weighted_zero (A F : PTm n) : Γ ⊢[PRAAx] weighted A F zero ≐ zero := by
  simpa [weighted, weightedF] using rec2_zero (Γ := Γ) zero weightedStep (pairT A F)

theorem weighted_succ (A F h : PTm n) :
    Γ ⊢[PRAAx] weighted A F (succ h) ≐ two * weighted A F h + shellMass A F h := by
  have read : Γ ⊢[PRAAx] weighted A F (succ h) ≐
      Syn.subst ![h, weighted A F h, pairT A F] weightedStep :=
    rec2_succ zero weightedStep h (pairT A F)
  rw [show Syn.subst ![h, weighted A F h, pairT A F] weightedStep =
      two * weighted A F h + shellMass (fstT (pairT A F)) (sndT (pairT A F)) h by
      simp [weightedStep]] at read
  have endpoint (j : PTm n) : Γ ⊢[PRAAx] shellStart (fstT (pairT A F)) j ≐ shellStart A j :=
    congrAp2 powF (congrMul (fst_pair A F) (.eqRefl j)) (.eqRefl two)
  have harmonic (j : PTm n) := congrAp2 (sumF hB) (endpoint j) (snd_pair (Γ := Γ) A F)
  exact read.eqTrans (congrAdd (.eqRefl _) (congrMonus (harmonic (succ h)) (harmonic h)))

private def bound (A F h : PTm n) : Fm PTm n :=
  le (weighted A F h + A*F) (A*F*pw two h)

ipra_subst bound [subst_le, subst_ap2]

private theorem weighted_bound (A F h : PTm n) : Γ ⊢[PRAAx] bound A F h := by
  have allStages : Γ ⊢[PRAAx] Fm.all (bound (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_bound]
    · unfold bound
      ipra_le 0 with -natEq (weighted_zero (Γ := Γ) A F) + 𝔞 A*𝔞 F*natEq (pw_zero (Γ := Γ) two)
    · let size := Syn.shift A
      let mesh := Syn.shift F
      let stage : PTm (n+1) := var 0
      let I := bound size mesh stage
      let Δ := I :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] bound size mesh stage := Prf.hyp0
      have step := weighted_succ (Γ := Δ) size mesh stage
      have growth := pw_succ (Γ := Δ) two stage
      have shell := shell_mass_le (Γ := Δ) size mesh stage
      change Δ ⊢[PRAAx] le (weighted size mesh (succ stage) + size*mesh) (size*mesh*pw two (succ stage))
      unfold bound at ih
      ipra_le 2*sl ih + sl shell with natEq step - 𝔞 size*𝔞 mesh*natEq growth
  simpa only [subst_bound, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using allStages.allE h

/-- Including the reciprocal at one, the weighted harmonic shell sum up
to shell (h) is at most (1+2A), scaled by (F2^h). -/
theorem reciprocal_shell_budget (A F h : PTm n) :
    Γ ⊢[PRAAx] le (S one F * pw two h + weighted A F (succ h))
      ((one+two*A)*F*pw two h) := by
  have atOne := S_at_one (Γ := Γ) F
  have stages := weighted_bound (Γ := Γ) A F (succ h)
  have growth := pw_succ (Γ := Γ) two h
  have remove := le_add_right (Γ := Γ) (weighted A F (succ h)) (A*F)
  unfold bound at stages
  ipra_le sl stages + sl remove with -𝔞 (pw two h)*natEq atOne - 𝔞 A*𝔞 F*natEq growth

#print axioms reciprocal_shell_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalShellBudget
