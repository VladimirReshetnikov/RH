import IPRADerivations.Algebra.DividedPowers.CurveThetaQuotient
import IPRADerivations.Algebra.DividedPowers.TableWeakening

/-! # Preserve a theta identity when adding hypotheses -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ Δ : List (Fm PTm n)}

theorem curveThetaTest.change_context {c : TableContext Γ} {a b z k m P : PTm n} {e : Carrier c}
    (h : curveThetaTest c a b z k m P e) (lift : ∀ {f}, (Γ ⊢[PRAAx] f) → (Δ ⊢[PRAAx] f)) :
    curveThetaTest (changeContext c lift) a b z k m P (contextHom c lift e) := by
  unfold curveThetaTest thetaPolynomialTest at h ⊢
  dsimp only at h ⊢
  have eq := congrArg (contextHom c lift) h
  simp only [RationalMap.H, RationalMap.K, map_add, map_sub, map_mul, map_pow, map_ofNat,
    contextHom_table] at eq ⊢
  exact eq

#print axioms curveThetaTest.change_context

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
