import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerFactorMultinomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerDigitsDecrease

/-! Count words with a prescribed last direction. A zero digit contributes
nothing, so truncation of the predecessor word cannot affect this count. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)

def mode (b j N v : PTm n) :=
  monus one (eqb (entry (degreeCounts b j N) v) zero) *
    multinomial (degreeCounts b (monus j (pw b v)) N) N
ipra_subst mode

def modeBody : PTm 2 :=
  mode (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def modes (b j N i : PTm n) := ap2 (sumF modeBody) i (pairT b (pairT j N))
ipra_subst modes

theorem mode_at (b j N v : PTm n) :
    Γ ⊢[PRAAx] inst2 modeBody v (pairT b (pairT j N)) ≐ mode b j N v := by
  ipra_eval [modeBody,subst_mode]

theorem modes_zero (b j N : PTm n) : Γ ⊢[PRAAx] modes b j N zero ≐ zero :=
  sum_zero _ _

theorem modes_succ (b j N i : PTm n) :
    Γ ⊢[PRAAx] modes b j N (succ i) ≐ modes b j N i + mode b j N i :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (mode_at _ _ _ _))

theorem mode_zero (b j N v : PTm n) (hz : Γ ⊢[PRAAx] entry (degreeCounts b j N) v ≐ zero) :
    Γ ⊢[PRAAx] mode b j N v ≐ zero :=
  mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq hz)

theorem mode_of_positive (b j N v : PTm n) (hp : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v)) :
    Γ ⊢[PRAAx] mode b j N v ≐ multinomial (degreeCounts b (monus j (pw b v)) N) N :=
  (congrMul (Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le hp)) (.eqRefl _)).eqTrans
    (one_mul _)

theorem mode_ratio (b j N v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hv : Γ ⊢[PRAAx] lt v N) :
    let A := degreeCounts b j N
    Γ ⊢[PRAAx] totalDegree A N * mode b j N v ≐ entry A v * multinomial A N := by
  intro A
  ipra_cases (zero_or_succ (entry A v)) as [hz,pos] with [hb,hj,hv]
  · ipra_rw [mode_zero b j N v hz,hz,mul_zero,zero_mul]
  have hp := Common.one_le_of_pos pos
  exact (congrMul (.eqRefl _) (mode_of_positive b j N v hp)).eqTrans
    (multinomial_decrease _ _ _ _ hv (lower_decrease _ _ _ _ hb hj hv hp))

#print axioms mode_at
#print axioms modes_zero
#print axioms modes_succ
#print axioms mode_zero
#print axioms mode_of_positive
#print axioms mode_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
