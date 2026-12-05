import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerProductTransport
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct

/-! The exact finite Euler combination can be bounded row by row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerProductFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (subst_power bound_congr)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalMetric (bounded)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerProductTransport (combination_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_eulerCombination {k : ℕ} (σ : Fin n → PTm k) (p q r : PTm n) :
    Syn.subst σ (eulerCombination p q r) =
      eulerCombination (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ r) := by
  simp only [eulerCombination,subst_qmul,subst_power,PTm.subst_num]

def combinedBody (f g h : PTm 2) : PTm 2 := eulerCombination f g h

theorem combined_body_at (f g h : PTm 2) (i x : PTm n) :
    inst2 (combinedBody f g h) i x = eulerCombination (inst2 f i x) (inst2 g i x) (inst2 h i x) :=
  subst_eulerCombination _ _ _ _

private theorem combination_one : Γ ⊢[PRAAx] eulerCombination (qone : PTm n) qone qone ≐ qone :=
  (qmul_congr (qone_power _) ((qmul_congr (qone_power _) (.eqRefl _)).eqTrans
    (qmul_one_right _ qone_canonical))).eqTrans (qmul_one_right _ qone_canonical)

private def foldLaw (f g h : PTm 2) (N x : PTm n) : Fm PTm n :=
  qprod (combinedBody f g h) N x ≐ eulerCombination (qprod f N x) (qprod g N x) (qprod h N x)

ipra_subst foldLaw [subst_eulerCombination]

private theorem fold_step (f g h : PTm 2) (i x : PTm n)
    (ih : Γ ⊢[PRAAx] foldLaw f g h i x) : Γ ⊢[PRAAx] foldLaw f g h (succ i) x := by
  have right : Γ ⊢[PRAAx] inst2 (combinedBody f g h) i x ≐
      eulerCombination (inst2 f i x) (inst2 g i x) (inst2 h i x) := by
    rw [combined_body_at]
    exact .eqRefl _
  exact (product_succ (combinedBody f g h) i x).eqTrans
    ((qmul_congr ih right).eqTrans ((combination_product _ _ _ _ _ _).eqTrans (by
      ipra_congr (eulerCombination (var 0) (var 1) (var 2) : PTm 3)
        with [(product_succ f i x).eqSymm,(product_succ g i x).eqSymm,(product_succ h i x).eqSymm]
        using [subst_eulerCombination])))

/-- The product of the combined factors is the Euler combination of the
three literal finite products. The table bodies share the same data. -/
theorem combined_fold (f g h : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] qprod (combinedBody f g h) N x ≐
      eulerCombination (qprod f N x) (qprod g N x) (qprod h N x) := by
  have all : Γ ⊢[PRAAx] .all (foldLaw f g h (var 0) (Syn.shift x)) := by
    ipra_qfind [subst_foldLaw]
    · have right : Γ ⊢[PRAAx] eulerCombination (qprod f zero x) (qprod g zero x) (qprod h zero x) ≐ qone := by
        refine Prf.eqTrans ?_ combination_one
        ipra_congr (eulerCombination (var 0) (var 1) (var 2) : PTm 3)
          with [product_zero f x,product_zero g x,product_zero h x] using [subst_eulerCombination]
      exact (product_zero (combinedBody f g h) x).eqTrans right.eqSymm
    · exact fold_step f g h (var 0) (Syn.shift x) Prf.hyp0
  change Γ ⊢[PRAAx] foldLaw f g h N x
  simpa only [subst_foldLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

theorem combined_fold_bound (f g h : PTm 2) (N x A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] factorsBounded (combinedBody f g h) N x A B) :
    Γ ⊢[PRAAx] bounded (eulerCombination (qprod f N x) (qprod g N x) (qprod h N x)) (pw A N) (pw B N) :=
  bound_congr (combined_fold f g h N x) (.eqRefl _) (.eqRefl _)
    (uniform_product_bound (combinedBody f g h) N x A B hB rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerProductFold
