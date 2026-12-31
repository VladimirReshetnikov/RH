import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianSensitivityOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductVariation

/-! # Entrywise variation of the retained filling operator

Every entry is a product of d minors. A minor has radius at most
R = (r J)^r when the dimensions are at most r and both sets of
matrix entries have modulus at most J ≥ 1. Its variation is at most
sensitivity(r,J) P/Q for entry perturbations of size P/Q. The cost
for the product is d R^(d-1) times this variation. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_entryDistances entry_distance_at)
open GaussianCharacteristicSensitivity (sensitivity subst_sensitivity sensitivity_mono)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianTranslatedNonconstant (recode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteProduct (product_distance)
open GaussianRationalMetric (qsub distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (budget subst_budget)
open GaussianScalarDeterminantVariation (determinant_distance)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid)
open TerminalFillingMinorAction (minorTable subst_minorTable selectionIn subst_selectionIn
  selection_in_at minor_at)
open SpreadColumnBasis.Short (heights subst_heights)
open private factors from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D A B X Y d r J P Q k : PTm n}

/-- Compare each pair of original matrices in its own dimension. -/
def entriesClose (D A B d P Q : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  entryDistances (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0))
    (dimension (entry (Syn.shift D) (var 0))) (Syn.shift P) (Syn.shift Q))

ipra_subst entriesClose [Syn.shift_subst,Syn.subst_shift,subst_entryDistances,subst_dimension,subst_entry]

theorem close_at (h : Γ ⊢[PRAAx] entriesClose D A B d P Q) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entryDistances (entry A k) (entry B k) (dimension (entry D k)) P Q := by
  ipra_elim h at k with [hk] using [entriesClose,subst_entryDistances,subst_dimension,subst_entry]

private theorem recode_distance {a b : PTm n} (h : Γ ⊢[PRAAx] distanceBounded a b P Q) :
    Γ ⊢[PRAAx] distanceBounded (recode a) (recode b) P Q := by
  have e : Γ ⊢[PRAAx] qsub a b ≐ qsub (recode a) (recode b) := by
    unfold recode
    ipra_gauss_eq
  exact bound_congr e (.eqRefl _) (.eqRefl _) h

private theorem minor_cell_distance {b m i j : PTm n}
    (hx : Γ ⊢[PRAAx] selectionIn X m b) (hy : Γ ⊢[PRAAx] selectionIn Y m b)
    (h : Γ ⊢[PRAAx] entryDistances A B b P Q) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] distanceBounded (cell (minorTable A X Y b m) i j) (cell (minorTable B X Y b m) i j) P Q := by
  have xi := selection_in_at hx hi
  have old := entry_distance_at A B b P Q _ _ h xi (selection_in_at hy hj)
  have recoded := recode_distance old
  exact distance_congr (minor_at A X Y b m i j hi hj xi).eqSymm (minor_at B X Y b m i j hi hj xi).eqSymm
    (.eqRefl P) (.eqRefl Q) recoded

theorem minor_entry_distances {b m : PTm n}
    (hx : Γ ⊢[PRAAx] selectionIn X m b) (hy : Γ ⊢[PRAAx] selectionIn Y m b)
    (h : Γ ⊢[PRAAx] entryDistances A B b P Q) :
    Γ ⊢[PRAAx] entryDistances (minorTable A X Y b m) (minorTable B X Y b m) m P Q := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hx,hy,h] using
    [subst_selectionIn,subst_minorTable,subst_entryDistances,subst_cell]
  exact minor_cell_distance hx hy h hi hj

theorem factor_distance (hx : Γ ⊢[PRAAx] diagramRowValid D X d)
    (hy : Γ ⊢[PRAAx] diagramRowValid D Y d) (hr : Γ ⊢[PRAAx] heights D d r)
    (hq : Γ ⊢[PRAAx] le one Q) (ha : Γ ⊢[PRAAx] entriesBounded D A d J)
    (hb : Γ ⊢[PRAAx] entriesBounded D B d J) (h : Γ ⊢[PRAAx] entriesClose D A B d P Q)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] distanceBounded (factor D A X Y k) (factor D B X Y k) (sensitivity r J * P) Q := by
  have x := diagram_row_at _ _ _ _ hx hk
  have y := diagram_row_at _ _ _ _ hy hk
  exact distance_radius_mono_same hq (mul_le_mul_right P (sensitivity_mono J (height_le hr hk)))
    (determinant_distance _ _ _ J P Q hq
      (minor_entry_bounds _ _ _ _ _ _ x y (entries_at ha hk))
      (minor_entry_bounds _ _ _ _ _ _ x y (entries_at hb hk))
      (minor_entry_distances x y (close_at h hk)))

private theorem radius_le {m : PTm n} (hj : Γ ⊢[PRAAx] le one J) (hm : Γ ⊢[PRAAx] le m r) :
    Γ ⊢[PRAAx] le (pw (r*J) m) (pw (r*J) r) := by
  ipra_cases lt_or_le zero r as [pos,small] with [hj,hm]
  · exact pw_le_pw_exp (Common.one_le_mul _ _ pos hj) hm
  · exact le_congr (.eqRefl _) (congrAp2 powF (le_antisymm hm (le_trans small (zero_le _))) (.eqRefl _))
      (le_refl _)

/-- Error numerator for entry perturbations bounded by P/Q. -/
def variation (r J d P : PTm n) := budget (pw (r*J) r) (sensitivity r J * P) d

ipra_subst variation

theorem value_distance (hx : Γ ⊢[PRAAx] diagramRowValid D X d)
    (hy : Γ ⊢[PRAAx] diagramRowValid D Y d) (hr : Γ ⊢[PRAAx] heights D d r)
    (hj : Γ ⊢[PRAAx] le one J) (hq : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] entriesBounded D A d J) (hb : Γ ⊢[PRAAx] entriesBounded D B d J)
    (h : Γ ⊢[PRAAx] entriesClose D A B d P Q) :
    Γ ⊢[PRAAx] distanceBounded (value D A X Y d) (value D B X Y d) (variation r J d P) Q := by
  refine product_distance factors factors d (pairT (pairT D A) (pairT X Y)) (pairT (pairT D B) (pairT X Y))
    (pw (r*J) r) (sensitivity r J * P) Q hq ?_
  ipra_enter [hk] with [hx,hy,hr,hj,hq,ha,hb,h] using
    [subst_diagramRowValid,subst_heights,subst_entriesBounded,subst_entriesClose,subst_sensitivity]
  have cap := radius_le hj (height_le hr hk)
  refine .andI (bound_congr (factor_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) ?_)
    (.andI (bound_congr (factor_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) ?_) ?_)
  · exact bounded_radius_mono_same (le_refl _) cap (factor_bound hx hy hr ha hk)
  · exact bounded_radius_mono_same (le_refl _) cap (factor_bound hx hy hr hb hk)
  · exact distance_congr (factor_at _ _ _ _ _).eqSymm (factor_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (factor_distance hx hy hr hq ha hb h hk)

theorem operator_distance {i j : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hr : Γ ⊢[PRAAx] dimensions D d r) (hj : Γ ⊢[PRAAx] le one J) (hq : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] entriesBounded D A d J) (hb : Γ ⊢[PRAAx] entriesBounded D B d J)
    (h : Γ ⊢[PRAAx] entriesClose D A B d P Q)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj' : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] distanceBounded (cell (operator D A d) i j) (cell (operator D B d) i j)
      (variation r J d P) Q :=
  distance_congr (operator_at D A d hi hj').eqSymm (operator_at D B d hi hj').eqSymm (.eqRefl _) (.eqRefl _)
    (value_distance (decoded_valid _ _ _ hd) (decoded_valid _ _ _ hd) (heights_of_dimensions hd hr hi)
      hj hq ha hb h)

/-- The error numerator is independent of both the precision Q and
the number of retained fillings. Taking P = 2 gives the two-error bound. -/
theorem operator_entry_distances (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hr : Γ ⊢[PRAAx] dimensions D d r) (hj : Γ ⊢[PRAAx] le one J) (hq : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] entriesBounded D A d J) (hb : Γ ⊢[PRAAx] entriesBounded D B d J)
    (h : Γ ⊢[PRAAx] entriesClose D A B d P Q) :
    Γ ⊢[PRAAx] entryDistances (operator D A d) (operator D B d) (retainedFillingCount D d)
      (variation r J d P) Q := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj'] with [hd,hr,hj,hq,ha,hb,h] using
    [subst_fillingValid,subst_dimensions,subst_entriesBounded,subst_entriesClose,
      subst_operator,subst_retainedFillingCount,subst_variation,subst_cell]
  exact operator_distance hd hr hj hq ha hb h hi hj'

#print axioms subst_entriesClose
#print axioms close_at
#print axioms recode_distance
#print axioms minor_cell_distance
#print axioms minor_entry_distances
#print axioms factor_distance
#print axioms radius_le
#print axioms subst_variation
#print axioms value_distance
#print axioms operator_distance
#print axioms operator_entry_distances

end LeanProofs.IPRA.Analysis.GaussianFillingAction
