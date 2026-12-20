import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitColumn

/-! Evaluate a replayed direction at an arbitrary natural argument. After
the lift is reduced the result agrees with the Gaussian dot product of
the label powers and the matching source entries. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (unitDirections unitValues unitData subst_unitData)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalFubini (rowSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_dot_row (E : PTm 2) (p F S H Q b m d z Y s i k x t l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (rows : Γ ⊢[PRAAx] unitDirections E F m Y k x) (hl : Γ ⊢[PRAAx] lt l F) :
    let R := ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k
    let A := entry (powerSites (succ d) (visibleNat z) Q b m) s
    Γ ⊢[PRAAx] qAgrees p (succ H) (inst2 visibleMonomial l (pairT t R))
      (inst2 (rowSumBody (powerGrid E)) l (pairT m (unitData x t A i))) := by
  intro R A
  refine q_agree_congr (visible_monomial R t l).eqSymm (power_row E m x t A i l).eqSymm ?_
  exact q_agree_natural_qmul hp (q_agree_self _ _ hp)
    (ReplayLinear.unit_dot E p F S H Q b m d z Y s i k x l hp hs hi hl rows)

theorem value_dot (E : PTm 2) (p F S H Q b m d z Y s i k x t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (rows : Γ ⊢[PRAAx] unitDirections E F m Y k x) :
    Γ ⊢[PRAAx] qAgrees p (succ H)
      (visibleNat (value F (ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k) t))
      (powerSum E m x t (entry (powerSites (succ d) (visibleNat z) Q b m) s) i) := by
  let R := ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k
  let A := entry (powerSites (succ d) (visibleNat z) Q b m) s
  refine q_agree_congr (visible_sum (VectorGrid.monomial coefficient) F (pairT t R)).eqSymm
    (power_exchange E F m Y k x t A i rows) ?_
  refine q_agree_sum visibleMonomial (rowSumBody (powerGrid E)) p (succ H) F (pairT t R)
    (pairT m (unitData x t A i)) hp ?_
  unfold R A
  ipra_enter [hl] with [hp,hs,hi,rows] using [subst_prime,subst_pairT,ReplaySource.subst_dot,
    ReplayLinear.subst_unitValues,ReplayLinear.subst_unitDirections,subst_unitData,subst_entry,
    subst_powerSites,subst_visibleNat]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact value_dot_row E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi rows hl

#print axioms value_dot_row
#print axioms value_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
