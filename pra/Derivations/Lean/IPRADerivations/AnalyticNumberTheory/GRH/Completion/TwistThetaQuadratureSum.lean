import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDyadicQuadrature
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.CongruenceTactic

/-! A weighted fold of the left-endpoint harmonic shells. The weight
of the shell at index g is proportional to 2^(-g). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaQuadratureSum

open_ipra
open TwistThetaDyadicQuadrature (shellMass shell_mass_bound subst_shellMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def parameters (K k F : PTm n) : PTm n := pairT (pairT K k) F

private def weightedStep : PTm 3 :=
  let chart := fstT (var 2)
  two*var 1+shellMass (fstT chart) (sndT chart) (sndT (var 2)) (var 0)

private def weightedF : PR 2 := rec2 zero weightedStep

/-- At `succ h`, the numerator of the weighted sum over the first
`succ h` shells on the common scale `F * 2^h`. -/
def weighted (K k F h : PTm n) : PTm n := ap2 weightedF h (parameters K k F)

ipra_subst parameters
ipra_subst weighted [subst_ap2]

theorem weighted_zero (K k F : PTm n) : Γ ⊢[PRAAx] weighted K k F zero ≐ zero := by
  simpa only [weighted, weightedF, PTm.subst_zero] using rec2_zero (Γ := Γ) zero weightedStep (parameters K k F)

theorem weighted_succ (K k F h : PTm n) :
    Γ ⊢[PRAAx] weighted K k F (succ h) ≐ two*weighted K k F h+shellMass K k F h := by
  let p := parameters K k F
  let chart := fstT p
  have entries := fst_pair (Γ := Γ) (pairT K k) F
  have row : Γ ⊢[PRAAx] shellMass (fstT chart) (sndT chart) (sndT p) h ≐ shellMass K k F h := by
    ipra_congr (shellMass (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(congrFst entries).eqTrans (fst_pair K k), (congrSnd entries).eqTrans (snd_pair K k),
        snd_pair (pairT K k) F, .eqRefl h] using [subst_shellMass, chart, p, parameters]
  have step : Γ ⊢[PRAAx] weighted K k F (succ h) ≐ Syn.subst ![h, weighted K k F h, p] weightedStep :=
    rec2_succ zero weightedStep h p
  have read : Syn.subst ![h, weighted K k F h, p] weightedStep =
      two*weighted K k F h+shellMass (fstT chart) (sndT chart) (sndT p) h := by
    simp [weightedStep, subst_shellMass, chart]
  rw [read] at step
  exact step.eqTrans (congrAdd (.eqRefl _) row)

private def bound (K k F h : PTm n) : Fm PTm n :=
  le one K ⟶ le (weighted K k F h+k*F) (k*F*pw two h)

ipra_subst bound [subst_ap2]

private theorem weighted_bound (K k F h : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (weighted K k F h+k*F) (k*F*pw two h) := by
  suffices q : Γ ⊢[PRAAx] bound K k F h from q.impE hK
  ipra_qfind_at h with (bound (Syn.shift K) (Syn.shift k) (Syn.shift F) (var 0))
    (by exact ⟨le_QF _ _, le_QF _ _⟩) [subst_bound]
  · ipra_enter [_positive] using [bound]
    let Δ := le one K :: Γ
    have base := (congrAdd (weighted_zero (Γ := Δ) K k F) (.eqRefl (k*F))).eqTrans (zero_add _)
    have power := (congrMul (.eqRefl (k*F)) (pw_zero (Γ := Δ) two)).eqTrans (Common.mul_one_right _)
    exact le_congr base.eqSymm power.eqSymm (le_refl _)
  · ipra_step [ih] using [subst_bound]
    ipra_enter [positive] with [ih] using [bound]
    let A := Syn.shift K
    let B := Syn.shift k
    let C := Syn.shift F
    let s : PTm (n+1) := var 0
    let Δ := le one A :: bound A B C s :: Γ.map Fm.shift
    have previous : Δ ⊢[PRAAx] le (weighted A B C s+B*C) (B*C*pw two s) := ih.impE positive
    have shell : Δ ⊢[PRAAx] le (shellMass A B C s) (B*C) := shell_mass_bound A B C s positive
    have step := weighted_succ (Γ := Δ) A B C s
    have pow := pw_succ (Γ := Δ) two s
    change Δ ⊢[PRAAx] le (weighted A B C (succ s)+B*C) (B*C*pw two (succ s))
    ipra_le 2*sl previous+sl shell with natEq step-Groth.ι (IPRA.Q.mk Δ B)*Groth.ι (IPRA.Q.mk Δ C)*natEq pow

/-- With (W) the kth root of the time cutoff, the whole shell-weighted
quadrature budget is at most (2 k W) after division by (F 2^h). -/
theorem weighted_shell_budget (K k F h W : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (W*weighted K k F (succ h)) (two*k*W*F*pw two h) := by
  have budget := le_trans (le_add_right (weighted K k F (succ h)) (k*F)) (weighted_bound K k F (succ h) hK)
  refine le_congr (.eqRefl _) ?_ (mul_le_mul_left W budget)
  exact (congrMul (.eqRefl W) (congrMul (.eqRefl (k*F)) (pw_succ two h))).eqTrans (by ipra_ring)

#print axioms weighted_succ
#print axioms weighted_shell_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaQuadratureSum
