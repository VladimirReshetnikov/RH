import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborModularCount

/-! The modular count and the centered integral count agree
before any scaling or estimates on the automorphism weights. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open SpreadMassOrbit (mass)
open SpreadMassFormula (subst_lower)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (credit credit_at density)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def systems (A : Program) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶
    system A.base.forms A.params.targets (inst1 A.params.forms (Syn.shift y))
      (inst1 A.base.size (Syn.shift y)) (pairT (var 0) (Syn.shift y)))

theorem weighted_equal (A : Program) (radius : PTm 1) (y : PTm n)
    (h : Γ ⊢[PRAAx] systems A y) :
    Γ ⊢[PRAAx] mass (credit A.weights (count (check A radius) radius A.base.size)) (inst1 A.counts y) y ≐
      mass (credit A.weights (count (congruences A radius) radius A.base.size)) (inst1 A.counts y) y := by
  unfold mass
  apply sum_congr_bounded
  ipra_enter [ht] using [subst_inst1]
  rw [credit_at,credit_at]
  exact congrMul (.eqRefl _) (count_equal A radius _ _ (h.allOpen.wk.impE ht))

theorem density_of_modular (A : Program) (radius : PTm 1) (p i f x D a : PTm n)
    (h : Γ ⊢[PRAAx] systems A (pairT (succ i) x))
    (v : Γ ⊢[PRAAx] density A (count (congruences A radius) radius A.base.size) p i f x D a) :
    Γ ⊢[PRAAx] density A (count (check A radius) radius A.base.size) p i f x D a := by
  dsimp only [density]
  ipra_rw [weighted_equal A radius _ h] using [subst_lower]
  exact v

#print axioms density_of_modular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
