import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Reserve enough space to enumerate every ordered coupling list and prefactor at a given degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def span (r d : PTm n) := pw (succ r) d
ipra_subst span

def horizon (r d U : PTm n) :=
  span d U * (span r d * (span d d * succ d))
ipra_subst horizon [subst_span]

/-- A word for the prefactor, two words for the ordered list of
(edge, power) pairs, and the length. The length distinguishes empty
products and lists that differ by trailing zero digits. -/
def tag (r d U L E J z : PTm n) :=
  span d U * (span r d * (span d d * L + J) + E) + z
ipra_subst tag [subst_span]

def letter (d U i : PTm n) := rem i (span d U)
def labels (r d U i : PTm n) := rem (quo i (span d U)) (span r d)
def powers (r d U i : PTm n) := rem (quo (quo i (span d U)) (span r d)) (span d d)
def blocks (r d U i : PTm n) := quo (quo (quo i (span d U)) (span r d)) (span d d)
ipra_subst letter [subst_span]
ipra_subst labels [subst_span]
ipra_subst powers [subst_span]
ipra_subst blocks [subst_span]

theorem span_positive (r d : PTm n) : Γ ⊢[PRAAx] le one (span r d) :=
  pw_one_le (Common.one_le_succ r) d

theorem fits_span (r d L E : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) : Γ ⊢[PRAAx] lt E (span r d) :=
  lt_of_lt_of_le hE (le_trans (pw_le_pw L (le_succ_self _))
    (pw_le_pw_exp (Common.one_le_succ r) hL))

private theorem slot_bound {x y a b : PTm n} (hx : Γ ⊢[PRAAx] lt x a)
    (hy : Γ ⊢[PRAAx] lt y b) : Γ ⊢[PRAAx] lt (a*y+x) (a*b) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _) (Order.mul_add_lt_mul hy hx)

theorem tag_bound (r d U L E J z : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) (hJ : Γ ⊢[PRAAx] lt J (pw d L))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    Γ ⊢[PRAAx] lt (tag r d U L E J z) (horizon r d U) :=
  slot_bound hz (slot_bound (fits_span _ _ _ _ hL hE)
    (slot_bound (fits_span _ _ _ _ hL hJ) ((succ_monus_succ _ _).eqTrans hL)))

theorem blocks_bound (r d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (horizon r d U)) :
    Γ ⊢[PRAAx] le (blocks r d U i) d := by
  have pos (a b : PTm n) := Common.pos_of_one_le (span_positive (Γ := Γ) a b)
  exact (succ_monus_succ _ _).eqSymm.eqTrans (Division.quo_lt_of_lt_mul (pos d d)
    (Division.quo_lt_of_lt_mul (pos r d) (Division.quo_lt_of_lt_mul (pos d U) hi)))

#print axioms span_positive
#print axioms fits_span
#print axioms tag_bound
#print axioms blocks_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
