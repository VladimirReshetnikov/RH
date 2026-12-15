import IPRADerivations.Foundations.KroneckerDecrement
import IPRADerivations.Combinatorics.Multinomial.Decrement

/-! # Counting words by the last letter of a radix-encoded multi-index

The predecessor count for an unoccupied digit is zero. After clearing the
total degree, the contributions of the other letters add to the full
multinomial coefficient times that degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.KroneckerEncoding

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.KroneckerDegrees (decode subst_decode word word_bound)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

theorem lower_decrease (b j N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (decode b j N) v)) :
    Γ ⊢[PRAAx] decreaseAt (decode b j N) (decode b (monus j (pw b v)) N) N v := by
  unfold decreaseAt
  ipra_enter [ht] with [hb,hj,hv,pos] using [subst_entry,subst_decode,subst_eqb]
  exact lower_digit _ _ _ _ _ hb hj hv pos ht

#print axioms lower_decrease

def mode (b j N v : PTm n) :=
  monus one (eqb (entry (decode b j N) v) zero) *
    multinomial (decode b (monus j (pw b v)) N) N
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

theorem mode_zero (b j N v : PTm n) (hz : Γ ⊢[PRAAx] entry (decode b j N) v ≐ zero) :
    Γ ⊢[PRAAx] mode b j N v ≐ zero :=
  mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq hz)

theorem mode_of_positive (b j N v : PTm n) (hp : Γ ⊢[PRAAx] le one (entry (decode b j N) v)) :
    Γ ⊢[PRAAx] mode b j N v ≐ multinomial (decode b (monus j (pw b v)) N) N :=
  (congrMul (Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le hp)) (.eqRefl _)).eqTrans
    (one_mul _)

theorem mode_ratio (b j N v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hv : Γ ⊢[PRAAx] lt v N) :
    let A := decode b j N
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

theorem modes_prefix (b j N i : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hi : Γ ⊢[PRAAx] le i N) :
    let A := decode b j N
    Γ ⊢[PRAAx] totalDegree A N * modes b j N i ≐ totalDegree A i * multinomial A N := by
  dsimp only [modes,totalDegree]
  ipra_sum_lin on i [hv] with [hb,hj,hi] using [subst_decode,subst_multinomial]
  rw [degree_body_at]
  exact (congrMul (.eqRefl _) (mode_at _ _ _ _)).eqTrans
    (mode_ratio _ _ _ _ hb hj (lt_of_lt_of_le hv hi))

theorem modes_total (b j N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hpos : Γ ⊢[PRAAx] le one (totalDegree (decode b j N) N)) :
    Γ ⊢[PRAAx] modes b j N N ≐ multinomial (decode b j N) N :=
  Common.mul_cancel_eq (Common.pos_of_one_le hpos) (modes_prefix b j N N hb hj (le_refl _))

theorem word_modes_total (d N a k : PTm n)
    (w : Γ ⊢[PRAAx] word d N a (succ k)) (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] modes (succ d) a N N ≐ multinomial (decode (succ d) a N) N :=
  modes_total _ _ _ (Common.one_le_succ d) (word_bound _ _ _ _ w room)
    (le_congr (.eqRefl _) w.andE₂.eqSymm (Common.one_le_succ k))

#print axioms word_modes_total
#print axioms modes_prefix
#print axioms modes_total

end LeanProofs.IPRA.Combinatorics.Multinomial
