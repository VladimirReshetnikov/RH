import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityWeights

/-! Rescaling each input point by an independent Gaussian factor preserves the four-point identity, including when some of the factors vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityWeightedIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiSigmaParityBalance (balance)
local notation "PF" => TerminalVacuumJacobiSigmaParityBalance.prodF
local notation "timesName" => TerminalVacuumJacobiSigmaParityBalance.prod
open TerminalVacuumJacobiSigmaParityWeights (combine dressed collect)
open GaussianNameRingLaws (distributive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight (f g : PR 2) (a b c d e h x y z w : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d)
    (he : Γ ⊢[PRAAx] pointCN f e) (hh : Γ ⊢[PRAAx] pointCN f h)
    (hx : Γ ⊢[PRAAx] pointCN g x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] pointCN g z) (hw : Γ ⊢[PRAAx] pointCN g w)
    (eq : Γ ⊢[PRAAx] balance f a b c d e h) :
    Γ ⊢[PRAAx] balance (multiplyF (PF g) f)
      (dressed f g x y a) (dressed f g z w b)
      (dressed f g y w c) (dressed f g z x d) (dressed f g x w e) (dressed f g z y h) := by
  have p := multiply_fast _ _ _ _ (multiply_fast _ _ _ _ hx hy) (multiply_fast _ _ _ _ hz hw)
  let S := TerminalVacuumJacobiSigmaParityWeights.combine g x y z w
  have l := TerminalVacuumJacobiSigmaParityWeights.collect f g _ _ _ _ a b S hx hy hz hw ha hb p
  have m := TerminalVacuumJacobiSigmaParityWeights.collect f g _ _ _ _ c d S hy hw hz hx hc hd
    (TerminalVacuumJacobiSigmaParityWeights.alternate _ _ _ _ _ hx hy hz hw)
  have r := TerminalVacuumJacobiSigmaParityWeights.collect f g _ _ _ _ e h S hx hw hz hy he hh
    (TerminalVacuumJacobiSigmaParityWeights.outer _ _ _ _ _ hx hy hz hw)
  have z := GaussianNameRingLaws.distributive _ _ _ _ _ _ p (multiply_fast _ _ _ _ ha hb)
    (multiply_fast _ _ _ _ hc hd)
  have first := cross_trans _ _ _ _ _ _ (NameTactics.add_cross l m) (cross_symm _ _ _ _ z)
  exact cross_trans _ _ _ _ _ _ first (cross_trans _ _ _ _ _ _
    (NameTactics.multiply_cross p eq) (cross_symm _ _ _ _ r))

theorem transport (f g : PR 2) (a b c d e h A B C D E H : PTm n)
    (ha : Γ ⊢[PRAAx] crossEquivalent f g a A) (hb : Γ ⊢[PRAAx] crossEquivalent f g b B)
    (hc : Γ ⊢[PRAAx] crossEquivalent f g c C) (hd : Γ ⊢[PRAAx] crossEquivalent f g d D)
    (he : Γ ⊢[PRAAx] crossEquivalent f g e E) (hh : Γ ⊢[PRAAx] crossEquivalent f g h H)
    (eq : Γ ⊢[PRAAx] balance f a b c d e h) :
    Γ ⊢[PRAAx] balance g A B C D E H := by
  have l := NameTactics.add_cross (NameTactics.multiply_cross ha hb) (NameTactics.multiply_cross hc hd)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ l)
    (cross_trans _ _ _ _ _ _ eq (NameTactics.multiply_cross he hh))

#print axioms weight
#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityWeightedIdentity
