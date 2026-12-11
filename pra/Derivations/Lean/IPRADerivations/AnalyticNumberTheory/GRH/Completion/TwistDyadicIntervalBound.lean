import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistMomentRectanglePayment

/-!
# Dyadic interval bounds from uniform shifted-window energy

An energy bound for every shifted interval of length at most `m` supplies
the two square endpoint bounds at every dyadic step and the terminal
rectangle bound. These estimates bound the original signed interval.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistDyadicIntervalBound

open_ipra
open AbsDiff (absd)
open DyadicCharacterIntervals (rectangleAbs shiftedWindow windowAbs)
open TwistMomentRectangle (squareEnergy)
open TwistMomentRectanglePayment (rectangle_square_of_energy average_payment endpoint_payment)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Squared magnitudes of the `m` shifted windows of length `L` starting at `s`. -/
abbrev rowEnergy (f g : PTm 2) (s L m x : PTm n) : PTm n :=
  squareEnergy ⟨shiftedWindow f, shiftedWindow g⟩ m (pairT L (pairT s x))

ipra_subst rowEnergy [squareEnergy, subst_ap2, subst_pairT]

/-- At start `s`, each window of length `L ≤ m` has total energy at most `m·L`. -/
def energyFrom (f g : PTm 2) (s m x : PTm n) : Fm PTm n :=
  let L : PTm (n+1) := var 0
  let M := Syn.shift m
  .all (le L M ⟶ le (rowEnergy f g (Syn.shift s) L M (Syn.shift x)) (M*L))

ipra_subst energyFrom [Syn.shift_subst, Syn.subst_shift, subst_rowEnergy]

/-- The shifted-window energy estimate holds at every interval start. -/
def energyBudget (f g : PTm 2) (m x : PTm n) : Fm PTm n :=
  .all (energyFrom f g (var 0) (Syn.shift m) (Syn.shift x))

ipra_subst energyBudget [Syn.shift_subst, Syn.subst_shift, subst_energyFrom]

/-- Read the energy bound for one start and one admissible interval length. -/
theorem energy_at (f g : PTm 2) (s L m x : PTm n)
    (budget : Γ ⊢[PRAAx] energyBudget f g m x) (hL : Γ ⊢[PRAAx] le L m) :
    Γ ⊢[PRAAx] le (rowEnergy f g s L m x) (m*L) := by
  have atStart : Γ ⊢[PRAAx] energyFrom f g s m x := by
    ipra_elim budget at s using [energyBudget, subst_energyFrom]
  ipra_elim atStart at L with [hL] using [energyFrom, subst_rowEnergy]

/-- Every dyadic step is paid for by the energy of its two square endpoints. -/
theorem endpoint_budget_of_energy (f g : PTm 2) (s L m x B j : PTm n)
    (budget : Γ ⊢[PRAAx] energyBudget f g m x)
    (hR : Γ ⊢[PRAAx] le (pw two j) m) (hmB : Γ ⊢[PRAAx] le m (B*B)) :
    Γ ⊢[PRAAx] DyadicCharacterIntervals.endpointBudget f g s L x B j := by
  unfold DyadicCharacterIntervals.endpointBudget
  ipra_enter [hi] with [budget, hR, hmB] using [subst_energyBudget,
    DyadicCharacterIntervals.subst_rectangleAbs]
  let h : PTm (n+1) := pw two (var 0)
  have hh : _ ⊢[PRAAx] le h (Syn.shift m) :=
    le_trans (pw_le_pw_exp Common.one_le_two (le_of_lt hi)) hR
  have pay (start : PTm (n+1)) :
      _ ⊢[PRAAx] le (rectangleAbs f g start h h (Syn.shift x)) (Syn.shift B*h) :=
    le_congr (.eqRefl _) (mul_comm h (Syn.shift B))
      (endpoint_payment f g start h (Syn.shift m) (Syn.shift B) (Syn.shift x) hmB
        (rectangle_square_of_energy f g start h h (Syn.shift m) (Syn.shift x) hh
          (energy_at f g start h (Syn.shift m) (Syn.shift x) budget hh)))
  exact .andI (pay (Syn.shift s)) (pay (Syn.shift s+Syn.shift L))

/-- At a dyadic scale `2^j ≤ m ≤ 2·2^j`, the signed interval has
magnitude at most `(j+2)·B` when `L ≤ m` and `m ≤ B²`. -/
theorem window_bound_of_energy (f g : PTm 2) (s L m x B j : PTm n)
    (budget : Γ ⊢[PRAAx] energyBudget f g m x)
    (hR : Γ ⊢[PRAAx] le (pw two j) m) (hmR : Γ ⊢[PRAAx] le m (two*pw two j))
    (hL : Γ ⊢[PRAAx] le L m) (hmB : Γ ⊢[PRAAx] le m (B*B)) :
    Γ ⊢[PRAAx] le (windowAbs f g s L x) ((j+two)*B) := by
  have square := rectangle_square_of_energy f g s (pw two j) L m x hR
    (energy_at f g s L m x budget hL)
  exact DyadicCharacterIntervals.interval_bound f g s L x B j
    (endpoint_budget_of_energy f g s L m x B j budget hR hmB)
    (average_payment f g s (pw two j) L m B x hmR hL hmB square)

/-- For a mean-zero periodic row, the same bound holds for a prefix of any length. -/
theorem prefix_bound_of_energy (f g : PTm 2) (N m x B j : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ ap2 (sumF g) m x)
    (budget : Γ ⊢[PRAAx] energyBudget (perB f) (perB g) m (pairT m x))
    (hR : Γ ⊢[PRAAx] le (pw two j) m) (hmR : Γ ⊢[PRAAx] le m (two*pw two j))
    (hmB : Γ ⊢[PRAAx] le m (B*B)) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB f)) N (pairT m x))
      (ap2 (sumF (perB g)) N (pairT m x))) ((j+two)*B) := by
  have small := le_of_lt (Multiplicative.rem_lt' hm N)
  have bound := window_bound_of_energy (perB f) (perB g) zero (rem N m) m
    (pairT m x) B j budget hR hmR small hmB
  ipra_transport bound with [DyadicCharacterPrefix.prefix_reduce f g N m x hm mean]

#print axioms energy_at
#print axioms endpoint_budget_of_energy
#print axioms window_bound_of_energy
#print axioms prefix_bound_of_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistDyadicIntervalBound
