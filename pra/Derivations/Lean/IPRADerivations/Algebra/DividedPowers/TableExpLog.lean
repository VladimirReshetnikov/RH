import IPRADerivations.Algebra.DividedPowers.TableAntiderivative
import IPRADerivations.Algebra.DividedPowers.TablePicard
import IPRADerivations.Algebra.DividedPowers.TableLinearUniqueness

/-! # The exponential and the logarithm of divided-power tables are inverse

A logarithm of `f` is a table `h` with `h(0) = 0` and `h′·f = f′`
(`table_log`); an exponential of `h` is a table `Z` with `Z(0) = 1` and
`Z′ = h′·Z` (`table_exp_exists`). Both are determined one row beyond the
length of the context, and:

* `table_exp_log`: an exponential of a logarithm of `f` is `f`, for `f` with
  constant term one;
* `table_log_exp`: a logarithm of an exponential of `h` is `h`;
* `table_log_mul`: the sum of logarithms of `f` and `g` is a logarithm of
  `f·g`.

The first is the uniqueness of solutions of `Z′ = g·Z` (`table_linear_eq`);
the second is `table_log_unique`; the third is the product rule. That the
product of exponentials is an exponential of the sum is `slope_mul_log`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- An exponential of a logarithm of `f` is `f`, one row beyond the length. -/
theorem table_exp_log {f h Z : PTm n}
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S)
    (hZ : Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S)
    (log : slope c h * ofTable c f = slope c f) (exp : slope c Z = slope c h * ofTable c Z) :
    ofTable (atLength c (succ c.N)) Z = ofTable (atLength c (succ c.N)) f :=
  table_linear_eq c Z f (slope c h) hZ hf exp log.symm

/-- A logarithm of an exponential of `h` is `h`, one row beyond the length. -/
theorem table_log_exp {h h' Z : PTm n}
    (hZ : Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S)
    (z : Γ ⊢[PRAAx] entry h zero ≐ coeffZero c.q c.F)
    (z' : Γ ⊢[PRAAx] entry h' zero ≐ coeffZero c.q c.F)
    (exp : slope c Z = slope c h * ofTable c Z) (log : slope c h' * ofTable c Z = slope c Z) :
    ofTable (atLength c (succ c.N)) h' = ofTable (atLength c (succ c.N)) h :=
  table_log_unique c
    (table_unit_of_constant_inverse c Z (coeffUnit c.q c.F c.R c.S)
      ((mul_pair_congr _ _ _ _ (.eqRefl _) hZ).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR)))
    z' z log exp.symm

/-- The sum of logarithms of `f` and `g` is a logarithm of `f·g`. -/
theorem table_log_mul {f g h₁ h₂ : PTm n}
    (z₁ : Γ ⊢[PRAAx] entry h₁ zero ≐ coeffZero c.q c.F)
    (z₂ : Γ ⊢[PRAAx] entry h₂ zero ≐ coeffZero c.q c.F)
    (e₁ : slope c h₁ * ofTable c f = slope c f) (e₂ : slope c h₂ * ofTable c g = slope c g) :
    (Γ ⊢[PRAAx] entry (jetAdd c.q c.F (succ c.N) h₁ h₂) zero ≐ coeffZero c.q c.F) ∧
      slope c (jetAdd c.q c.F (succ c.N) h₁ h₂) *
          ofTable c (tableMul c.q c.F c.R c.S (succ c.N) f g) =
        slope c (tableMul c.q c.F c.R c.S (succ c.N) f g) := by
  refine ⟨(jet_add_at _ _ _ _ _ _ (Common.one_le_succ _)).eqTrans
    ((sum_congr _ _ z₁ z₂).eqTrans (empty_add_empty _ _)), ?_⟩
  rw [slope_add c _ _ _ (le_refl _), slope_mul c _ _ _ (le_refl _),
    of_table_mul_long c _ _ _ (le_succ_self _), ← e₁, ← e₂]
  ring

#print axioms table_exp_log
#print axioms table_log_exp
#print axioms table_log_mul

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
