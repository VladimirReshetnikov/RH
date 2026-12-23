import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalApproximateConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceApproximateLabel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairRefinement

/-! # A common comparison label for the entire partner table

A substitution preserving the relation carries an approximate root
to another approximate root after conjugation. Select one observed
label for that image and use it for every polynomial on the list.
-/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalConjugation (point point_bound subst_point)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open RationalPolynomialConjugation (approximate_conjugate reverse_conjugate)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSource (radius resolution nearLabel observed_near accuracy_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossRadius (F C m : PTm n) :=
  let A := coeffs C m
  succ (GaussianRationalVariableHornerBudget.size A (radius F m) (length A))

def crossMesh (F C m D : PTm n) :=
  succ (factorSize F C m)*resolution m (crossRadius F C m) D

def crossLabel (F C m u i D : PTm n) :=
  nearLabel F m u (point (value C m (root F m u i))) D

ipra_subst crossRadius [subst_coeffs,TerminalLatticeSource.subst_radius,
  GaussianRationalVariableHornerBudget.subst_size]
ipra_subst crossMesh [subst_factorSize,TerminalLatticeSource.subst_resolution,subst_crossRadius]
ipra_subst crossLabel [TerminalLatticeSource.subst_nearLabel,subst_point,subst_value,subst_root]

theorem cross_label (F C m u i D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] preserves F C m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (crossMesh F C m D) u) :
    let j := crossLabel F C m u i D
    Γ ⊢[PRAAx] lt j m ⋏
      distanceBounded (point (value C m (root F m u i))) (root F m u j) one D := by
  let T := resolution m (crossRadius F C m) D
  let z := root F m u i
  have hm := le_trans (Common.one_le_succ _) hi
  have ht : Γ ⊢[PRAAx] le one T := Common.one_le_succ _
  have ht' : Γ ⊢[PRAAx] le T (crossMesh F C m D) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _))
  have a := root_bounds F m u i _ hi rank (le_trans ht ht') hu
  have b : Γ ⊢[PRAAx] bounded (value C m z) (crossRadius F C m) one :=
    bounded_radius_mono_one (le_succ_self _) (TerminalCrossRemainder.horner (coeffs C m) _ z a.andE₁)
  exact observed_near F m u (point (value C m z)) (crossRadius F C m) D hm rank
    (Common.one_le_succ _) hd (le_trans ht' hu) (point_bound _ _ _ (le_refl _) b)
    (transformed F C m z T hm h ht a.andE₁ a.andE₂)

/-- Mesh demand at precision 1/R, independent of the observed label. -/
def crossBudget (F C L m R : PTm n) :=
  let D := budget F C L m R
  D + crossMesh F C m D

ipra_subst crossBudget [subst_budget,subst_crossMesh]

theorem cross_at_entry (F C L m u i R k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] preserves F C m) (hr : Γ ⊢[PRAAx] le one R)
    (hu : Γ ⊢[PRAAx] le (crossBudget F C L m R) u)
    (hk : Γ ⊢[PRAAx] lt k (length L)) :
    let j := crossLabel F C m u i (budget F C L m R)
    let P := entry L k
    let a := value (partner F C P m) m (root F m u i)
    let b := value P m (root F m u j)
    Γ ⊢[PRAAx] lt j m ⋏ distanceBounded (point a) b one R ⋏
      distanceBounded (point b) a one R := by
  intro j P a b
  let D := budget F C L m R
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_succ _
  have du : Γ ⊢[PRAAx] le D u := le_trans (le_add_right _ _) hu
  have loc := cross_label F C m u i D hi rank h hd (le_trans (le_add_left _ _) hu)
  have hj : Γ ⊢[PRAAx] lt j m := loc.andE₁
  have rad := (root_bounds F m u j D hj rank hd du).andE₁
  have paid := budget_at F C L m R k hk
  have h2 := le_trans hr (le_add_right R R)
  have err := defect F C P m u i (R+R) hi rank h2 (le_trans (le_add_right _ _) (le_trans paid du))
  have dp : Γ ⊢[PRAAx] le one (demand F P m R) := accuracy_positive _ _ _ h2
  have near := distance_radius_mono_den dp (le_trans (le_add_left _ _) paid) loc.andE₂
  have cmp : Γ ⊢[PRAAx] distanceBounded (point a) b one R :=
    approximate_conjugate P m (radius F m) R (value C m (root F m u i)) a (root F m u j)
      hr rad err near
  exact .andI hj (.andI cmp (reverse_conjugate hr (horner_canonical _ _ _) cmp))

#print axioms cross_label
#print axioms cross_at_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
