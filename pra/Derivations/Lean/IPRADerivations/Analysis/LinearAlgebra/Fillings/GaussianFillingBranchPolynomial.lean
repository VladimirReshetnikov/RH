import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchPivot
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianIntegralBinomial

/-! # Polynomial matrices for the branching substitution

On the power curve the first column remains a monomial. Every later
entry is a difference of two monomials, since elimination multiplies
each column by the pivot before subtraction. All slots use the same
degree bound, even when the groups have different dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianColumnElimination (pivot_column scaled_column)
open GaussianFillingAction (byGroup byGroup_at assignedDimensions assigned_dimension_at
  coordinateCount subst_coordinateCount coordinateIndex subst_coordinateIndex coordinateIndex_lt
  groupEvaluations groupEvaluations_cell)
open GaussianIntegralBinomial (monomial subst_monomial monomial_integral monomial_length
  monomial_value difference subst_difference difference_integral difference_length difference_value)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table table_length table_row_length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalPowerAlgebra (power_add)
open GaussianRationalReciprocal (power power_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral)
open SpreadMassFibers (covers)
open TerminalFillingProductAction (dimension subst_dimension)
open TerminalNullFrame.MinorSubst (powerVector power_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D E d M k y u i j : PTm n} {g : PTm 2}

def branchBound (E M u : PTm n) :=
  let l := pw u (coordinateCount E M)
  l + l

private def powerIndex (E p u i j : PTm n) := pw u (coordinateIndex E p i j)

private def branchEntry (E M p u m i j : PTm n) :=
  let L := branchBound E M u
  let e := powerIndex E p u
  below j one (monomial (e i zero) L)
    (difference (e m zero + e i j) (e m j + e i zero) L)

ipra_subst branchBound [pw,subst_coordinateCount]
ipra_subst powerIndex [pw,subst_coordinateIndex]
ipra_subst branchEntry [subst_branchBound,subst_powerIndex,subst_below,subst_monomial,subst_difference]

private def polyBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  branchEntry (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0) (var 1)

private def branchMatrix (E M p u m : PTm n) :=
  table polyBody m m (pairT (pairT E M) (pairT p (pairT u m)))

ipra_subst branchMatrix [subst_table]

private def matricesBody (g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let k := var 0
  let m := dimension (entry (fstT a) k)
  branchMatrix (fstT b) (fstT (sndT b)) (inst2 g k (sndT a)) (sndT (sndT b)) m

def branchPolys (g : PTm 2) (A E d M y u : PTm n) :=
  sequence (matricesBody g) d (pairT (pairT A y) (pairT E (pairT M u)))

ipra_subst branchPolys

private theorem matrices_at (g : PTm 2) (A E M y u : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (branchPolys g A E d M y u) k ≐
      branchMatrix E M (inst2 g k y) u (dimension (entry A k)) := by
  ipra_seq hk [matricesBody,subst_branchMatrix,subst_dimension,subst_entry,subst_inst2]

theorem branch_poly_length (g : PTm 2) (A E M y u : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] length (entry (branchPolys g A E d M y u) k) ≐ dimension (entry A k) :=
  (congrFst (matrices_at g A E M y u hk)).eqTrans (table_length _ _ _ _)

theorem branch_poly_row_length (g : PTm 2) (E M y u : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry A k))) :
    Γ ⊢[PRAAx] length (entry (entry (branchPolys g A E d M y u) k) i) ≐ dimension (entry A k) :=
  (congrFst (entry_congr (matrices_at g A E M y u hk) (.eqRefl i))).eqTrans
    (table_row_length _ _ _ _ _ hi)

private theorem poly_at (g : PTm 2) (E M y u : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry A k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry A k))) :
    Γ ⊢[PRAAx] cell (entry (branchPolys g A E d M y u) k) i j ≐
      branchEntry E M (inst2 g k y) u (dimension (entry A k)) i j := by
  refine (cell_congr (matrices_at g A E M y u hk) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  ipra_table hi hj [polyBody,subst_branchEntry]

theorem branch_poly_integral (g : PTm 2) (E M y u : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry A k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry A k))) :
    let P := cell (entry (branchPolys g A E d M y u) k) i j
    let L := branchBound E M u
    Γ ⊢[PRAAx] (length P ≐ succ L) ⋏ prefixIntegral P L := by
  dsimp only
  ipra_rw [poly_at g E M y u hk hi hj] using [subst_prefixIntegral]
  unfold branchEntry
  ipra_cases lt_or_le j one as [first,later]
  · ipra_rw [of_lt _ _ first] using [subst_prefixIntegral]
    exact .andI (monomial_length _ _) (monomial_integral _ _)
  · ipra_rw [of_le _ _ later] using [subst_prefixIntegral]
    exact .andI (difference_length _ _ _) (difference_integral _ _ _)

/-- Include the first row outside the lower dimension, which supplies the pivot. -/
private theorem power_entry (z : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hu : Γ ⊢[PRAAx] le one u) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] le i (dimension (entry A k)))
    (hj : Γ ⊢[PRAAx] le j (dimension (entry A k))) :
    let e := powerIndex E (inst2 g k y) u i j
    let w := powerVector u z (coordinateCount E M)
    let F := entry (byGroup g (groupEvaluations E w M) d y) k
    Γ ⊢[PRAAx] le e (pw u (coordinateCount E M)) ⋏ cell F i j ≐ power z e := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have fit := lt_congr (.eqRefl _) (assigned_dimension_at h hk) (branch_at b hk).andE₂.andE₂
  have ir := lt_of_le_of_lt hi fit
  have jr := lt_of_le_of_lt hj fit
  have idx := coordinateIndex_lt hp ir jr
  exact .andI (pw_le_pw_exp hu (le_of_lt idx))
    (ipra_chain [cell_congr (byGroup_at _ _ _ hk) (.eqRefl _) (.eqRefl _),
      groupEvaluations_cell _ hp ir jr,power_vector_at _ _ _ _ idx])

theorem branch_poly_value (z : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hu : Γ ⊢[PRAAx] le one u) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry A k)))
    (hj : Γ ⊢[PRAAx] lt j (dimension (entry A k))) :
    let w := powerVector u z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    Γ ⊢[PRAAx] evaluate (cell (entry (branchPolys g A E d M y u) k) i j) z ≐
      cell (entry (transformed A X d) k) i j := by
  intro w X
  let F := entry X k
  let m := dimension (entry A k)
  refine (evaluate_congr (poly_at g E M y u hk hi hj) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (cell_congr (transformed_at A X hk) (.eqRefl _) (.eqRefl _)).eqSymm)
  have first := power_entry z b c h hu hk (le_of_lt hi) (zero_le _)
  have hi' := Order.lt_succ_of_le (le_of_lt hi)
  unfold branchEntry
  ipra_cases lt_or_le j one as [base,tail] with [b,c,h,hu,hk,hi,hj,first,hi']
  · exact ipra_chain [evaluate_congr (of_lt _ _ base) (.eqRefl _),
      monomial_value z (le_trans first.andE₁ (le_add_right _ _)),
      ← recode_eq _ (power_canonical _ _), ← recode_congr first.andE₂,
      ← pivot_column F (entry F m) hi', ← cell_congr (.eqRefl _) (.eqRefl _) (Order.eq_zero_of_lt_one base)]
  · have pivot := power_entry z b c h hu hk (le_refl _) (zero_le _)
    have current := power_entry z b c h hu hk (le_of_lt hi) (le_of_lt hj)
    have last := power_entry z b c h hu hk (le_refl _) (le_of_lt hj)
    exact ipra_chain [evaluate_congr (of_le _ _ tail) (.eqRefl _),
      difference_value z (add_le_add₂ pivot.andE₁ current.andE₁) (add_le_add₂ last.andE₁ first.andE₁),
      qsub_congr (power_add _ _ _) (power_add _ _ _),
      ← qsub_congr (qmul_congr pivot.andE₂ current.andE₂) (qmul_congr last.andE₂ first.andE₂),
      ← scaled_column F (entry F m) hi' (Order.lt_succ_of_le (le_of_lt hj))
        (OrderTactics.ne_zero_of_one_le tail)]

#print axioms subst_branchBound
#print axioms subst_branchPolys
#print axioms branch_poly_length
#print axioms branch_poly_row_length
#print axioms branch_poly_integral
#print axioms branch_poly_value

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
