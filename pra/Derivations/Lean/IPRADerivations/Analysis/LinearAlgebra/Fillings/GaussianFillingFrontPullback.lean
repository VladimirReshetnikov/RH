import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontExtension
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchSeed
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # Pulling back an extended flag vector

Moving a new unit column past h old columns contributes the sign
(−1)^h. The adjoint thus recovers the smaller flag vector up to a
single sign determined by the two diagrams, with no denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianFillingAction (vector columns initialFilling)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalMetric (qnegative)
open GaussianRationalProductAlgebra (oneTerms product_one_of_terms)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminantLaplace (unitSign subst_unitSign sign_bit_even sign_bit_odd
  unit_sign_add unit_sign_canonical)
open SpreadCodedMatrixAlgebra (matScale matScale_congr matScale_one rightMap_canonical same_refl)
open SpreadMatrixTrace (same chain flip)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingProductAction (height subst_height fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d : PTm n}

/-- Only slots gaining a box contribute to the parity. -/
private def frontHeight : PTm 2 :=
  let h := height (entry (fstT (var 1)) (var 0))
  let H := height (entry (sndT (var 1)) (var 0))
  below h H h zero

def frontSign (A D d : PTm n) := unitSign (ap2 (sumF frontHeight) d (pairT A D))

ipra_subst frontSign

private theorem frontHeight_at (A D j : PTm n) :
    Γ ⊢[PRAAx] inst2 frontHeight j (pairT A D) ≐
      below (height (entry A j)) (height (entry D j)) (height (entry A j)) zero := by
  ipra_eval [frontHeight,subst_below,subst_height,subst_entry]

theorem frontSign_cases (A D d : PTm n) :
    Γ ⊢[PRAAx] (frontSign A D d ≐ qone) ⋎ (frontSign A D d ≐ qnegative qone) :=
  .orE (par_cases (ap2 (sumF frontHeight) d (pairT A D)))
    (.orI₁ (sign_bit_even _ Prf.hyp0)) (.orI₂ (sign_bit_odd _ Prf.hyp0))

private theorem frontSign_succ (A D j : PTm n) :
    Γ ⊢[PRAAx] frontSign A D (succ j) ≐ GaussianRationalHorner.qmul (frontSign A D j)
      (unitSign (below (height (entry A j)) (height (entry D j)) (height (entry A j)) zero)) := by
  unfold frontSign
  ipra_rw [sum_succ',frontHeight_at] using [subst_unitSign]
  exact unit_sign_add _ _

theorem front_clearing (A D W d : PTm n) :
    Γ ⊢[PRAAx] clearingProduct A D (frontInputs A W d) d ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  unfold oneTerms
  ipra_enter [hk] using [subst_frontInputs,subst_qone]
  ipra_rw [clearing_at]
  unfold clearing
  ipra_rw [frontInputs_pivot _ _ hk] using [subst_power]
  exact qone_power _

private theorem multiplier_of_pivot {F m : PTm n} (h H : PTm n)
    (p : Γ ⊢[PRAAx] cell F m zero ≐ qone) :
    Γ ⊢[PRAAx] multiplier F m h H ≐ unitSign (below h H h zero) := by
  unfold multiplier
  ipra_cases lt_or_le h H as [a,b] with [p]
  · ipra_rw [of_lt _ _ a,of_lt h zero a] using [subst_unitSign]
    exact (qmul_congr (.eqRefl _) p).eqTrans (qmul_one_right _ (unit_sign_canonical _))
  · ipra_rw [of_le _ _ b,of_le h zero b] using [subst_unitSign]
    exact (sign_bit_even _ par_zero).eqSymm

private theorem front_multiplier_prefix (A D W : PTm n) {j : PTm n}
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] multiplierProduct A D (frontInputs A W d) j ≐ frontSign A D j := by
  ipra_induct_upto j using [subst_multiplierProduct,subst_frontInputs,subst_frontSign]
  · refine (product_zero _ _).eqTrans ?_
    unfold frontSign
    ipra_rw [sum_zero] using [subst_unitSign]
    exact (sign_bit_even _ par_zero).eqSymm
  · ipra_step [ih,hi] with [hj] using [subst_multiplierProduct,subst_frontInputs,subst_frontSign]
    exact ipra_chain [product_succ _ _ _,qmul_congr ih ((multiplier_at _ _ _ _).eqTrans
      (multiplier_of_pivot _ _ (frontInputs_pivot _ _ (lt_of_lt_of_le hi hj)))),← frontSign_succ _ _ _]

theorem front_multiplier (A D W d : PTm n) :
    Γ ⊢[PRAAx] multiplierProduct A D (frontInputs A W d) d ≐ frontSign A D d :=
  front_multiplier_prefix A D W (le_refl d)

theorem front_pullback (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] same (rightMap (adjoint (embedding A D d) m k)
      (vector D (frontInputs A W d) d) k m one)
      (matScale (frontSign A D d) (vector A W d) k one) k one := by
  intro m k
  let X := frontInputs A W d
  let V := rightMap (adjoint (embedding A D d) m k) (vector D X d) k m one
  have e := chain (matScale_congr (front_clearing (Γ := Γ) A D W d) (same_refl V k one))
    (matScale_one _ _ _ (rightMap_canonical _ _ _ _ _))
  exact chain (flip e) (chain (branch_column X ha hd b r id)
    (matScale_congr (front_multiplier A D W d) (front_action W ha b r drop ia)))

#print axioms subst_frontSign
#print axioms frontHeight_at
#print axioms frontSign_cases
#print axioms frontSign_succ
#print axioms front_clearing
#print axioms multiplier_of_pivot
#print axioms front_multiplier_prefix
#print axioms front_multiplier
#print axioms front_pullback

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
