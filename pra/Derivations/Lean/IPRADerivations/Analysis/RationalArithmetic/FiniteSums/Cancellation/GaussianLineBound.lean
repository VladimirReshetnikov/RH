import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianRowBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianPhaseProduct

/-! Charge only the correlations surviving a complete set of
permutation shifts. Each shift has the original row sum, so an
upper bound JA for the total of the line charges suffices for
the row charge A. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPermutationSum (contract)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalFubini (column columnFirst columnSumBody subst_column)
open GaussianRealMeans (normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem increase {a b D v : PTm n} (h : Γ ⊢[PRAAx] price a D v) (h' : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] price b D v :=
  GaussianPositiveDifferences.positive_trans (GaussianPositiveDifferences.natural_order _ _ h') h

theorem line_prices (X p q c : PTm 2) (N J x z D A : PTm n)
    (hj : Γ ⊢[PRAAx] le one J)
    (perms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      contract p q (Syn.shift N) (pairT (var 0) (Syn.shift x))))
    (lines : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      price (inst2 c (var 0) (Syn.shift z)) (Syn.shift D)
        (column (shifts X p) (var 0) (Syn.shift J) (Syn.shift x))))
    (cost : Γ ⊢[PRAAx] le (ap2 (sumF c) N z) (J*A)) :
    Γ ⊢[PRAAx] price A D (sum X N x) := by
  have bound : Γ ⊢[PRAAx] price (J*A) D (columnFirst (shifts X p) J N x) := by
    refine increase (add_prices (columnSumBody (shifts X p)) c N D z (pairT J x) ?_) cost
    ipra_enter [hi] using [subst_price]
    ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_price,subst_column]
    exact lines.allOpen.wk.impE hi
  have avg := average_lines X p q N J x hj perms
  have eq : Γ ⊢[PRAAx] qmul (weight one one J)
      (qmul (naturalPoint D) (columnFirst (shifts X p) J N x)) ≐ qmul (naturalPoint D) (sum X N x) := by
    refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) avg)
    ipra_gauss_eq
  exact positive_congr (qsub_congr (.eqRefl _) eq) (normalize J A _ hj bound)

#print axioms line_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
