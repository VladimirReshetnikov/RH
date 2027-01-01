import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianCofactorPowers
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchPivot
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontPullback
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerPowers

/-! # Branching factors on the power curve

Every pivot is a monomial in the same variable. The clearing product
therefore just shifts coefficient indices. The multiplier also carries
the sign from the columns gaining a box. Neither identity uses division. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (byGroup subst_byGroup assignedDimensions subst_assignedDimensions
  coordinateCount subst_coordinateCount coordinateIndex subst_coordinateIndex groupEvaluations
  subst_groupEvaluations)
open GaussianKroneckerPowers (product_of_powers)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (power_composition)
open GaussianRationalReciprocal (power powerF power_zero)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminantLaplace (unitSign unit_sign_congr sign_bit_even product_of_signed_powers)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector)
open private frontHeight frontHeight_at from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontPullback

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E M y : PTm n} {g : PTm 2}

private def pivotDegree (g : PTm 2) (A E y u k : PTm n) :=
  pw u (coordinateIndex E (inst2 g k y) (dimension (entry A k)) zero)

ipra_subst pivotDegree [pw,subst_coordinateIndex,subst_inst2,subst_dimension,subst_entry]

private def degreeData (A D E y u : PTm n) := pairT (pairT A D) (pairT E (pairT y u))

private def degreeBody (g : PTm 2) (clear : Bool) : PTm 2 :=
  let A := fstT (fstT (var 1))
  let D := sndT (fstT (var 1))
  let V := sndT (var 1)
  let p := pivotDegree g A (fstT V) (fstT (sndT V)) (sndT (sndT V)) (var 0)
  let H := height (entry D (var 0))
  if clear then p * pred H else below (height (entry A (var 0))) H p zero

def clearingDegree (g : PTm 2) (A D E d y u : PTm n) :=
  ap2 (sumF (degreeBody g true)) d (degreeData A D E y u)

def multiplierDegree (g : PTm 2) (A D E d y u : PTm n) :=
  ap2 (sumF (degreeBody g false)) d (degreeData A D E y u)

def multiplierSign (A D d : PTm n) := ap2 (sumF frontHeight) d (pairT A D)

ipra_subst degreeData
ipra_subst [clearingDegree,multiplierDegree,multiplierSign]

private theorem clearing_degree_at (g : PTm 2) (A D E y u k : PTm n) :
    Γ ⊢[PRAAx] inst2 (degreeBody g true) k (degreeData A D E y u) ≐
      pivotDegree g A E y u k * pred (height (entry D k)) := by
  ipra_eval! [degreeBody,degreeData,subst_pivotDegree,subst_height,subst_entry]

private theorem multiplier_degree_at (g : PTm 2) (A D E y u k : PTm n) :
    Γ ⊢[PRAAx] inst2 (degreeBody g false) k (degreeData A D E y u) ≐
      below (height (entry A k)) (height (entry D k)) (pivotDegree g A E y u k) zero := by
  ipra_eval! [degreeBody,degreeData,subst_pivotDegree,subst_below,subst_height,subst_entry]

theorem clearingProduct_power (u z : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let w := powerVector u z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    Γ ⊢[PRAAx] clearingProduct A D X d ≐ power z (clearingDegree g A D E d y u) := by
  refine product_of_powers _ (degreeBody g true) _ _ _ _ ?_
  ipra_enter [hk] with [b,c,h] using [subst_branches,subst_covers,subst_assignedDimensions,
    subst_byGroup,subst_groupEvaluations,subst_powerVector,subst_coordinateCount,subst_degreeData]
  ipra_scope k sh Δ shifting [u,z]
  exact ipra_chain [clearing_at _ _ _ _,congrAp2 powerF (.eqRefl _) (power_pivot_at u' z' b c h hk),
    power_composition _ _ _,← congrAp2 powerF (clearing_degree_at _ _ _ _ _ _ _) (.eqRefl _)]

private theorem multiplier_power {F m z p : PTm n} (h H : PTm n)
    (e : Γ ⊢[PRAAx] cell F m zero ≐ power z p) :
    Γ ⊢[PRAAx] multiplier F m h H ≐ qmul (unitSign (below h H h zero)) (power z (below h H p zero)) := by
  unfold multiplier
  ipra_cases lt_or_le h H as [a,b] with [e]
  · exact ipra_chain [of_lt _ _ a,qmul_congr (.eqRefl _) e,
      ← qmul_congr (unit_sign_congr (of_lt _ _ a)) (congrAp2 powerF (of_lt _ _ a) (.eqRefl _))]
  · exact ipra_chain [of_le _ _ b,← qmul_one_right _ qone_canonical,
      ← qmul_congr (sign_bit_even _ par_zero) (power_zero z),
      ← qmul_congr (unit_sign_congr (of_le _ _ b)) (congrAp2 powerF (of_le _ _ b) (.eqRefl _))]

theorem multiplierProduct_power (u z : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let w := powerVector u z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    Γ ⊢[PRAAx] multiplierProduct A D X d ≐
      qmul (unitSign (multiplierSign A D d)) (power z (multiplierDegree g A D E d y u)) := by
  refine product_of_signed_powers _ frontHeight (degreeBody g false) _ _ _ _ _ ?_
  ipra_enter [hk] with [b,c,h] using [subst_branches,subst_covers,subst_assignedDimensions,
    subst_byGroup,subst_groupEvaluations,subst_powerVector,subst_coordinateCount,subst_degreeData]
  ipra_scope k sh Δ shifting [u,z]
  exact ipra_chain [multiplier_at _ _ _ _,multiplier_power _ _ (power_pivot_at u' z' b c h hk),
    ← qmul_congr (unit_sign_congr (frontHeight_at _ _ _))
      (congrAp2 powerF (multiplier_degree_at _ _ _ _ _ _ _) (.eqRefl _))]

#print axioms subst_pivotDegree
#print axioms subst_degreeData
#print axioms subst_clearingDegree
#print axioms subst_multiplierDegree
#print axioms subst_multiplierSign
#print axioms clearing_degree_at
#print axioms multiplier_degree_at
#print axioms clearingProduct_power
#print axioms multiplier_power
#print axioms multiplierProduct_power

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
