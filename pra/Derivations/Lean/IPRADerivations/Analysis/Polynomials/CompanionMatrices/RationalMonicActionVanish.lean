import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianResidueDotZero
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionIntegerOrbit

/-! # Vanishing of a multiplication matrix modulo a natural number

For a monic integral relation, divisibility of every input coefficient
passes to every cell of the multiplication matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range)
open GaussianResidueDot (dot_zero_right)
open RationalGaussianEmbedding (embed)
open SpreadNeighborIntegralResidue (holds subst_holds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action_vanishes (F G m i j D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (vanishing : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      holds (embed (cell (Syn.shift G) (var 0) zero)) (Syn.shift D) zero))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] holds (cell (action F G m) i j) D zero := by
  ipra_rw [action_dot _ _ _ _ _ hi hj] using [subst_holds]
  refine dot_zero_right _ _ _ _ _ _ hD ?_ ?_
  · ipra_enter [hb] with [hF,hi] using [subst_actionOrbit,subst_slot,subst_integerRows]
    exact action_orbit_integer _ _ _ _ _ hF (slot_range _ _ hi) hb
  · ipra_enter [hb] using [subst_actionWeights]
    ipra_rw [action_weights_at _ _ _ hb] using [subst_holds]
    exact vanishing.allOpen.wk.impE hb

#print axioms action_vanishes

end LeanProofs.IPRA.Analysis.RationalMonicAction
