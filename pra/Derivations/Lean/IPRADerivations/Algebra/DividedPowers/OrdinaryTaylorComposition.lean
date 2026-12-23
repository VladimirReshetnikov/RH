import IPRADerivations.Algebra.DividedPowers.OrdinaryEvaluation
import IPRADerivations.Algebra.DividedPowers.OrdinaryExpression
import IPRADerivations.Algebra.FiniteSeries.EvaluationComposition

/-! # Substitution in Taylor sums and fixed expressions

The Taylor sum may have any term count, independent of the precision.
One can therefore substitute in all successive derivatives of the same
polynomial, including the empty sum after the coefficients run out. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem hom_jet_expr {A : Type} [CommRing A] (g : Jet c →+* A) (e : SeriesExpr (PTm n)) :
    g (ofJet c (jetExpr c.q c.F c.R c.S c.N e)) =
      e.value (fun X => g (ofJet c X)) := by
  rw [of_jet_expr]
  induction e <;> simp only [SeriesExpr.value, map_one, map_add, map_neg, map_mul, *]

theorem evaluation_taylor (f : PTm 2) (Y U X m P : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y U) :
    let N := succ c.N
    let j := ofJet (atLength c N)
    let E Z := j (taylorAt f c.q c.F c.R c.S N m Z P)
    evaluation c Y low (E U) = E X := by
  refine of_jet_congr (atLength c (succ c.N))
    ((eval_jet_taylor_comp f c.q c.F c.R c.S c.N (succ c.N) m Y U P one c.hq c.hF c.hR low
      (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqTrans ?_)
  ipra_rw [recover] using [subst_taylorAt]

#print axioms hom_jet_expr
#print axioms evaluation_taylor

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
