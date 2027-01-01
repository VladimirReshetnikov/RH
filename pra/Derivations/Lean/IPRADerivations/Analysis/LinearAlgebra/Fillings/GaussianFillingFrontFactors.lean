import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontExtension
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontMinor

/-! # Inserting one common row preserves the product of principal Gram minors

The first column of the extended input is the new basis vector.
Each positive minor loses its unit pivot. A slot of height zero
has the empty determinant on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (initialFilling subst_initialFilling initialFilling_at factor factor_at
  value grams subst_grams grams_at)
open GaussianFrontGram (frontBlock frontRow)
open GaussianInitialSelectors (initialRows subst_initialRows)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalHorner (subst_qzero)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingMinorAction (minorTable subst_minorTable)
open TerminalFillingProductAction (height dimension subst_height subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h H m A D d : PTm n}

theorem front_block (W m : PTm n) : Γ ⊢[PRAAx] frontBlock (front W m) W m := by
  refine .andI (front_pivot _ _) (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [hi] using [subst_cell,subst_front,subst_qzero]
    exact front_first_zero _ hi
  · ipra_enter [hj] using [subst_cell,subst_front,subst_qzero]
    exact front_last_zero _ hj
  · ipra_enter [hi,hj] using [frontRow,subst_cell,subst_front]
    exact front_interior _ hi hj

private theorem empty_det (X : PTm n) :
    Γ ⊢[PRAAx] scalarDet X zero ≐ GaussianRationalSyntheticDivision.qone :=
  GaussianPolynomialDeterminant.empty_evaluation _ _ _

theorem front_factor (W : PTm n) (lo : Γ ⊢[PRAAx] le h H)
    (hi : Γ ⊢[PRAAx] le H (succ h)) (fit : Γ ⊢[PRAAx] le H m)
    (drop : Γ ⊢[PRAAx] lt h H ⋎ (h ≐ zero)) :
    Γ ⊢[PRAAx] scalarDet (minorTable (gram (front W m) (succ m) (succ m))
      (initialRows H) (initialRows H) (succ m) H) H ≐
      scalarDet (minorTable (gram W m m) (initialRows h) (initialRows h) m h) h := by
  ipra_cases lt_or_le h H as [lt,le] with [lo,hi,fit,drop]
  · ipra_rw [le_antisymm hi lt] using [subst_scalarDet,subst_minorTable,subst_initialRows]
    exact front_minor h (front_block _ _) (le_trans lo fit)
  · have z : _ ⊢[PRAAx] h ≐ zero :=
      .orE drop (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0 le.wk)) Prf.hyp0
    ipra_rw [le_antisymm le lo,z] using [subst_scalarDet,subst_minorTable,subst_initialRows]
    exact (empty_det _).eqTrans (empty_det _).eqSymm

private theorem read_factor (D W : PTm n) {k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    let P := initialFilling D d
    let H := height (entry D k)
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] factor D (grams D W d) P P k ≐
      scalarDet (minorTable (gram (entry W k) m m) (initialRows H) (initialRows H) m H) H := by
  dsimp only [factor]
  ipra_rw [grams_at D W hk,initialFilling_at D hk] using [subst_minorTable,subst_scalarDet]

private theorem read_front (W : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    {k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    let P := initialFilling D d
    let Q := initialFilling A d
    Γ ⊢[PRAAx] factor D (grams D (frontInputs A W d) d) P P k ≐ factor A (grams A W d) Q Q k := by
  refine ipra_chain [read_factor D (frontInputs A W d) hk,?_,← read_factor A W hk]
  have step := branch_at b hk
  have dim := room_at r hk
  ipra_rw [frontInputs_at A W hk,dim.andE₁] using [subst_minorTable,subst_scalarDet,subst_gram]
  exact front_factor _ step.andE₁ step.andE₂.andE₁ dim.andE₂ (dropped_at drop hk)

theorem front_value (W : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d) :
    let P := initialFilling D d
    let Q := initialFilling A d
    Γ ⊢[PRAAx] value D (grams D (frontInputs A W d) d) P P d ≐ value A (grams A W d) Q Q d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [b,r,drop] using [subst_branches,subst_room,subst_dropped,
    subst_frontInputs,subst_grams,subst_initialFilling]
  exact ipra_chain [factor_at _ _ _ _ _,read_front _ b r drop hk,← factor_at _ _ _ _ _]

#print axioms front_block
#print axioms front_factor
#print axioms front_value

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
