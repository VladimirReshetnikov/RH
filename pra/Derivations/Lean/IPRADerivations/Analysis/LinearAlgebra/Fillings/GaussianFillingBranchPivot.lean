import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelPairing
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerCurve
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianNonzeroProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerNonzero

/-! # Nonvanishing of the branching pivots on the power curve

The pivot at a slot is the first entry of the first row outside the lower
dimension. Every such entry is a power of the same nonzero parameter.
Neither the omitted last rows nor the heights need to be uniform. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (byGroup subst_byGroup byGroup_at assignedDimensions
  subst_assignedDimensions assigned_dimension_at coordinateCount subst_coordinateCount
  coordinateIndex coordinateIndex_lt groupEvaluations subst_groupEvaluations groupEvaluations_cell
  labelled)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (product_canonical product_nonzero)
open GaussianRationalHorner (canonical canonical_congr subst_canonical qzero subst_qzero)
open GaussianRationalPowerNonzero (power_nonzero)
open GaussianRationalReciprocal (power power_canonical)
open GaussianScalarColumnSelection (cell_congr)
open SpreadMassFibers (covers subst_covers)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingProductAction (dimension subst_dimension)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector power_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D W d E M y k z : PTm n} {g : PTm 2}

theorem clearingProduct_of_pivots
    (pivots : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      let q := cell (entry (Syn.shift W) (var 0)) (dimension (entry (Syn.shift A) (var 0))) zero
      canonical q ⋏ neg (q ≐ qzero))) (D : PTm n) :
    let q := clearingProduct A D W d
    Γ ⊢[PRAAx] canonical q ⋏ neg (q ≐ qzero) := by
  refine .andI (product_canonical _ _ _) (product_nonzero _ _ _ ?_)
  ipra_enter [hk] using [subst_canonical,subst_qzero]
  have pivot := pivots.allOpen.wk.impE hk
  ipra_rw [clearing_at] using [subst_canonical]
  exact .andI (power_canonical _ _) (power_nonzero _ _ pivot.andE₁ pivot.andE₂)

theorem power_pivot_at (u z : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry A k)
    let w := powerVector u z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    Γ ⊢[PRAAx] cell (entry X k) m zero ≐ power z (pw u (coordinateIndex E (inst2 g k y) m zero)) := by
  intro m w X
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have hi := lt_congr (.eqRefl _) (assigned_dimension_at h hk) (branch_at b hk).andE₂.andE₂
  have hj := lt_of_le_of_lt (zero_le _) hi
  exact ipra_chain [cell_congr (byGroup_at _ _ _ hk) (.eqRefl _) (.eqRefl _),
    groupEvaluations_cell w hp hi hj,power_vector_at _ _ _ _ (coordinateIndex_lt hp hi hj)]

theorem clearingProduct_nonzero (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    let L := labelled g D E d M y
    let w := powerVector (diagramRadix L d) z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    let q := clearingProduct A D X d
    Γ ⊢[PRAAx] canonical q ⋏ neg (q ≐ qzero) := by
  refine clearingProduct_of_pivots ?_ D
  ipra_enter [hk] with [b,c,h,hc,hz] using [subst_branches,subst_covers,subst_assignedDimensions,
    subst_canonical,subst_qzero,subst_byGroup,subst_groupEvaluations,subst_powerVector,subst_coordinateCount]
  ipra_scope k sh Δ shifting [D,E,d,M,y,z]
  have e := power_pivot_at (diagramRadix (labelled g D' E' d' M' y') d') z' b c h hk
  exact .andI (canonical_congr e (power_canonical _ _))
    (.impI ((power_nonzero _ _ hc.wk hz.wk).impE (e.wk.eqSymm.eqTrans Prf.hyp0)))

#print axioms clearingProduct_of_pivots
#print axioms power_pivot_at
#print axioms clearingProduct_nonzero

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
