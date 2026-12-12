import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCofinal

/-! A uniform norm cap for the paid Jacobi windows. The original
Gaussian and wrapped phase bounds pay one finite head, then the
cofinal tail estimate pays all later rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindowBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiCofinal (head head_tail)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiLatticeRows (weight_bound)
open TerminalVacuumJacobiSummand (sample wave phaseOrder phaseIndex order_positive)
open TerminalVacuumJacobiWindow (window body_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def rowCap : PTm n := num 6*C
def cap : PTm n := one+head one*rowCap

ipra_subst rowCap [pw]

private theorem sample_bounded (p q N c d : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i) (num 3*C) one := by
  let O := phaseOrder N
  let r := remainder (phaseIndex N a b i) O
  have hO := order_positive N hN
  exact bounded_product_one_right (le_refl one)
    (weight_bound q (zabs (wave N b i)) (two*N) c d (Common.one_le_mul _ _ Common.one_le_two hN) hd)
    (root_sample_bounded p O r hO (le_of_lt (remainder_range _ _ hO)))

private theorem finite_bound (p q N c d K : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (window p q N c d K a b) (K*rowCap) one := by
  ipra_qsum_bound rowCap one [_hj] with [hN,hd] using [window,subst_data,subst_rowCap]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have termAt (back : Bool) := sample_bounded (sh p) (sh q) (sh N) (sh c) (sh d)
    (w a) (w b) (mode back (sh N) (w b) j) hN hd
  have pair := bounded_sum_same (le_refl one) (termAt false) (termAt true)
  exact bound_congr (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j (w a) (w b)).eqSymm
    (by unfold rowCap; ipra_ring) (.eqRefl _) pair

/-- The norm of the original shifted window has one absolute bound
independent of cutoff, torsion denominator, and observation clocks. -/
theorem uniform_bound (p q N c d K : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le d c)
    (hK : Γ ⊢[PRAAx] le (head one) K) (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q)) :
    Γ ⊢[PRAAx] bounded (window p q N c d K a b) cap one :=
  norm_from_distance_same (le_refl one) (head_tail p q N c d K one a b hN hd hc (le_refl one) hK hour)
    (finite_bound p q N c d (head one) a b hN hd)

#print axioms uniform_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindowBound
