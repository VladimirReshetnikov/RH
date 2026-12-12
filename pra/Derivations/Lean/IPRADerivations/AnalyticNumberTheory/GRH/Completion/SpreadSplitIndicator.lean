import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAdmissible

/-! On a successful restriction every phase equals one. Otherwise
the support sum must vanish. In these two cases the contribution
is exactly the size of the support times the computed bit. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_cases all_fail)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadClassMass (unitPhase subst_unitPhase unit_hit)
open GaussianRationalHorner (qmul qzero subst_qzero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row rowFirst rowBody row_entry)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalNaturalScale (natural_point_zero natScale_as_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cancels (A L X : PTm 2) (V d g w : PTm n) :=
  accepted A L X V d g w ≐ zero ⟶ row (grid A L X) d V (pairT g w) ≐ qzero

ipra_subst cancels [GaussianRationalFubini.subst_row,subst_qzero]

theorem full (A L X : PTm 2) (p N s V z d g : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] accepted A L X V d g (data p N s z) ≐ one) :
    Γ ⊢[PRAAx] row (grid A L X) d V (pairT g (data p N s z)) ≐
      qmul (naturalPoint V) (naturalPoint one) := by
  refine Prf.eqTrans ?_ ((constant_sum (naturalPoint one) V).eqTrans (natScale_as_product _ _))
  ipra_qsum_congr [hi] with [hp,h] using [subst_data,subst_accepted,subst_naturalPoint]
  have same := agrees _ _ _ _ _ _ _ _ _ _ _ h hi
  exact (grid_at _ _ _ _ _ _ _ _ _ _).eqTrans (unit_hit _ _ _ hp same)

theorem bit_congr (V : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] qmul (naturalPoint V) (naturalPoint x) ≐ qmul (naturalPoint V) (naturalPoint y) := by
  refine qmul_congr (.eqRefl _) ?_
  ipra_congr (naturalPoint (var 0) : PTm 1) with [e]

theorem line_value (A L X : PTm 2) (p N s V z d g : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] cancels A L X V d g (data p N s z)) :
    let w := data p N s z
    Γ ⊢[PRAAx] inst3 (line A L X) d g (pairT V w) ≐
      qmul (naturalPoint V) (naturalPoint (accepted A L X V d g w)) := by
  intro w
  refine (line_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_cases (all_cases (checkAt A L X) V (pairT d (pairT g w))) as [miss,hit] with [hp,h]
  · refine (h.impE miss).eqTrans (Prf.eqSymm ?_)
    exact (bit_congr V miss).eqTrans ((qmul_congr (.eqRefl _) natural_point_zero).eqTrans
      (qmul_zero_right _))
  · exact (full _ _ _ _ _ _ _ _ _ _ hp hit).eqTrans (bit_congr V hit).eqSymm

#print axioms full
#print axioms line_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
