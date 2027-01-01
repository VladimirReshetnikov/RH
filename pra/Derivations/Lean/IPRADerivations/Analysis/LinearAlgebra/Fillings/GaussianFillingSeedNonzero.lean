import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBufferValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedIndex
import IPRADerivations.Foundations.SequenceEntries

/-! # The initial row survives labelling and padding

Assign each group its identity matrix. Evaluation recovers the seed column,
whose entry at the initial filling is one. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingExtension (fits)
open GaussianFillingOccupancy (assigned_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData
  sum_zero_of_terms zeroTerms)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianScalarColumnSelection (cell_congr)
open SpreadCodedMatrixAlgebra (subst_matId)
open SpreadMassFibers (covers subst_covers)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y H i : PTm n} {g : PTm 2}

theorem identityInputs_byGroup (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] byGroup g (identityInputs E M) d y ≐ identityInputs D d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_assignedDimensions,subst_covers,subst_identityInputs,
    subst_byGroup,subst_entry]
  ipra_scope k sh Δ shifting [E,M]
  have hx := assigned_at (assigned_byGroup (identityInputs E' M') c) hk
  refine ipra_chain [hx.andE₂,identityInputs_at _ hx.andE₁, ?_, ← identityInputs_at _ hk]
  ipra_rw [assigned_dimension_at h hk] using [subst_matId]

theorem seed_vector (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    Γ ⊢[PRAAx] vector D (byGroup g (identityInputs E M) d y) d ≐ seed D d := by
  ipra_rw [identityInputs_byGroup c h] using [subst_vector]
  change Γ ⊢[PRAAx] seedAt D d (columns D d) ≐ seedAt D d (initialFilling D d)
  ipra_rw [init] using [subst_seedAt]

theorem labelled_seed_value (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let L := labelled g D E d M y
    let w := labelValues E (identityInputs E M) M
    Γ ⊢[PRAAx] scalarDot (flagBuffer L d H)
      (monomialColumn w (diagramRadix L d) (coordinateCount E M) (succ H)) (succ H) i zero ≐
      cell (seed D d) i zero := by
  intro L w
  have kept := lt_congr (.eqRefl _) (labelled_count g D E d M y).eqSymm hi
  have v := seed_vector c h init
  exact ipra_chain [← buffer_value w (labelled_valid g E M y hd) kept (labelled_range hd c h hi) size,
    labelled_samples (identityInputs E M) hd c h hi,cell_congr v (.eqRefl _) (.eqRefl _)]

private theorem zero_row_dot {B X N j : PTm n}
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift B) (Syn.shift i) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] scalarDot B X N i j ≐ qzero := by
  refine sum_zero_of_terms _ _ _ ?_
  unfold zeroTerms
  ipra_enter [he] using [subst_scalarData]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (row.allOpen.wk.impE he) (.eqRefl _),
    qmul_zero_left _]

theorem labelled_seed_nonzero (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H) :
    let B := flagBuffer (labelled g D E d M y) d H
    Γ ⊢[PRAAx] neg (Fm.all (lt (var 0) (Syn.shift (succ H)) ⟶
      cell (Syn.shift B) (Syn.shift (seedIndex D d)) (var 0) ≐ qzero)) := by
  intro B
  have v := labelled_seed_value hd c h init size (seedIndex_spec hd fit).andE₁
  have unit := v.eqTrans (seedIndex_one hd fit)
  exact .impI (gaussian_one_nonzero.impE (unit.eqSymm.wk.eqTrans (zero_row_dot Prf.hyp0)))

#print axioms identityInputs_byGroup
#print axioms seed_vector
#print axioms labelled_seed_value
#print axioms labelled_seed_nonzero

end LeanProofs.IPRA.Analysis.GaussianFillingAction
