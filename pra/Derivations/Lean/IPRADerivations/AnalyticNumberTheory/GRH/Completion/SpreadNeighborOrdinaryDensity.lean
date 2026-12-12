import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinarySystem

/-! Retain the automorphism weights of the stored compact
classes. Only the cardinality in each credit is replaced by
the natural congruence count on its ordinary form. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadMassOrbit (mass)
open SpreadMassFormula (subst_lower)
open SpreadNeighborShellSampling (credit credit_at density)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ordinary_credit (A : Program) (Z : Family) (hf : A.base.forms = Z.forms)
    (hv : A.params.targets = Z.storedTargets) (hs : A.base.size = Z.size)
    (radius : PTm 1) (y : PTm n) (hn : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] A.integralClasses Z y) :
    let W := A.compact.weights
    let N := inst1 A.compact.counts y
    Γ ⊢[PRAAx] mass (credit W (A.storedCount radius)) N y ≐
      mass (credit W (A.naturalCount Z radius)) N y := by
  dsimp only [mass]
  apply sum_congr_bounded
  ipra_enter [ht] with [hn] using [subst_inst1]
  rw [credit_at,credit_at]
  have c := A.class_system Z (var 0) (Syn.shift y) hn (h.allOpen.wk.impE ht)
  exact congrMul (.eqRefl _) (A.unscaled_count Z hf hv hs radius _ _ c)

theorem ordinary_density (A : Program) (Z : Family) (hf : A.base.forms = Z.forms)
    (hv : A.params.targets = Z.storedTargets) (hs : A.base.size = Z.size)
    (radius : PTm 1) (p i f x D a : PTm n)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (h : Γ ⊢[PRAAx] A.integralClasses Z (pairT (succ i) x))
    (v : Γ ⊢[PRAAx] density A.compact (A.naturalCount Z radius) p i f x D a) :
    Γ ⊢[PRAAx] density A.compact (A.storedCount radius) p i f x D a := by
  have u := A.positive_size Z hs i x pos
  dsimp only [density]
  ipra_rw [A.ordinary_credit Z hf hv hs radius _ u h] using [subst_lower]
  exact v

#print axioms ordinary_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
