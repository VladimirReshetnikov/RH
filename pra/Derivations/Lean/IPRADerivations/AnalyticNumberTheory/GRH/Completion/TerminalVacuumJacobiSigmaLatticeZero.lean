import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriod

/-! The sigma zero at the origin propagates to every lattice
point. Translation also reflects vanishing, with no division by
the section itself. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeZero

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaMeshZero (sigma_zero)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period sigma_return)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplier_name undo_name)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def vanishes (B d H : PTm n) (a b : ZT n) :=
  crossEquivalent sigmaF zeroF (sigma B d H a b) zero

theorem forward (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] vanishes B d H (displace (two*B) a u) (displace (two*B) b v) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have e := sigma_period B d H a b u v hB hd
  refine cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ e) ?_
  unfold vanishes at h
  ipra_name_ring with [h,sigma_name B d H a b hB hd,multiplier_name _ d a b u v hN hd]

theorem backward (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] vanishes B d H (displace (two*B) a u) (displace (two*B) b v)) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have e := sigma_return B d H a b u v hB hd
  refine cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ e) ?_
  unfold vanishes at h
  ipra_name_ring with [h,undo_name _ d a b u v hN hd,
    sigma_name B d H (displace (two*B) a u) (displace (two*B) b v) hB hd]

theorem lattice_zero (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ea : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat (two*B)*u))
    (eb : Γ ⊢[PRAAx] ZT.eq b (ZT.ofNat (two*B)*v)) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have atOrigin := sigma_zero B d H zero hB hd
  have same := sigma_congr B d H a b (displace (two*B) o u) (displace (two*B) o v) hB hd
    (by ipra_lc [displace] ZT.toZ_eq ea) (by ipra_lc [displace] ZT.toZ_eq eb)
  exact cross_trans _ _ _ _ _ _ same (forward B d H o o u v hB hd atOrigin)

#print axioms forward
#print axioms backward
#print axioms lattice_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeZero
