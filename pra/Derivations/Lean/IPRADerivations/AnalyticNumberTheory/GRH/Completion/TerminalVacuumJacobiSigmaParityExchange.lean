import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityNative

/-! Swap the middle pair of factors in a product of Gaussian names while preserving the independent observation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityExchange

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (multiply_associative multiply_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem swap (f g h : PR 2) (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN g b)
    (hc : Γ ⊢[PRAAx] pointCN h c) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f (multiplyF g h)) (multiplyF g (multiplyF f h))
      (multiplyData f (multiplyF g h) a (multiplyData g h b c))
      (multiplyData g (multiplyF f h) b (multiplyData f h a c)) := by
  have l := cross_symm _ _ _ _ (multiply_associative _ _ _ _ _ _ ha hb hc)
  have m := NameTactics.multiply_cross (multiply_commutative _ _ _ _ ha hb) hc
  have r := multiply_associative _ _ _ _ _ _ hb ha hc
  exact cross_trans _ _ _ _ _ _ l (cross_trans _ _ _ _ _ _ m r)

theorem exchange (f g : PR 2) (a b x y : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hx : Γ ⊢[PRAAx] pointCN g x) (hy : Γ ⊢[PRAAx] pointCN g y) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (multiplyF f f) (multiplyF g g))
      (multiplyF (multiplyF f g) (multiplyF f g))
      (multiplyData (multiplyF f f) (multiplyF g g) (multiplyData f f a b) (multiplyData g g x y))
      (multiplyData (multiplyF f g) (multiplyF f g) (multiplyData f g a x) (multiplyData f g b y)) := by
  have l := multiply_associative _ _ _ _ _ _ ha hb (multiply_fast _ _ _ _ hx hy)
  have m := NameTactics.multiply_cross ha (swap _ _ _ _ _ _ hb hx hy)
  have r := cross_symm _ _ _ _ (multiply_associative _ _ _ _ _ _ ha hx (multiply_fast _ _ _ _ hb hy))
  exact cross_trans _ _ _ _ _ _ l (cross_trans _ _ _ _ _ _ m r)

#print axioms swap
#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityExchange
