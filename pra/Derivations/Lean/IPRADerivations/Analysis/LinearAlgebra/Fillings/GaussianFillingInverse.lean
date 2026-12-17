import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDecodedDelta

/-! A right inverse in each original dimension gives a right inverse
on the increasing fillings. This works with identity entries up to
canonical recoding, including products computed by rightMap. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount compact_dot compactFactors compactLeft compactRight
  subst_compactLeft subst_compactRight)
open TerminalFillingDiagramRows (increasingFillings subst_increasingFillings increasing_filling_at
  diagramRowValid subst_diagramRowValid decodedFilling subst_decodedFilling decoded_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalRightInverseRank (identityCells identityRow subst_identityCells)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq subst_recode)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianRationalFiniteProduct (product_congr_bounded)
open TerminalFillingProductAction (dimension subst_dimension height subst_height)
open TerminalFillingDiagramRows (diagramHeights subst_diagramHeights height_at diagram_row_at
  decoded_identity_delta)
open TerminalFillingIdentityMinor (selected_identity_cells)
open TerminalWeylCoefficientSplit (identityFilling identity_filling_body_at subst_identityMinor)

def identities (D A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    identityCells (entry (Syn.shift A) (var 0)) (dimension (entry (Syn.shift D) (var 0))))

ipra_subst identities [Syn.shift_subst,Syn.subst_shift,subst_identityCells,subst_dimension,subst_entry]

theorem identity_at {D A d k : PTm n} (h : Γ ⊢[PRAAx] identities D A d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] identityCells (entry A k) (dimension (entry D k)) := by
  ipra_elim h at k with [hk] using [identities,subst_identityCells,subst_dimension,subst_entry]

theorem identity_value (D A P Q d : PTm n) (h : Γ ⊢[PRAAx] identities D A d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] value D A P Q d ≐ identityFilling P Q (diagramHeights D d) d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hp,hq] using [subst_identities,subst_diagramRowValid,subst_diagramHeights]
  ipra_scope k sh Δ shifting [D,A,P,Q,d]
  have u := selected_identity_cells _ _ _ _ _ (identity_at h hk)
    (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk)
  refine (factor_at D' A' P' Q' k).eqTrans (u.eqTrans ?_)
  refine Prf.eqTrans ?_ (identity_filling_body_at P' Q' (diagramHeights D' d') k).eqSymm
  ipra_rw [height_at D' d' k hk]

theorem operator_identity (D A d : PTm n) {i j : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] identities D A d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator D A d) i j ≐ delta i j :=
  (operator_at _ _ _ hi hj).eqTrans ((identity_value _ _ _ _ _ h (decoded_valid _ _ _ hd)
    (decoded_valid _ _ _ hd)).eqTrans (decoded_identity_delta D d i j hi hj))

theorem operator_inverse (D A B d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] identities D (composition D A B d) d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] identityCells (rightMap (operator D A d) (operator D B d) b b b) b := by
  dsimp only
  unfold identityCells identityRow
  ipra_enter [hi,hj] with [hd,h] using [subst_fillingValid,subst_identities,subst_composition,
    subst_rightMap,subst_operator,subst_retainedFillingCount,subst_cell,subst_recode,subst_delta]
  have e := operator_identity _ _ _ hd h hi hj
  refine Prf.eqTrans (recode_congr (operator_mul _ _ _ _ hd hi hj).eqSymm) ?_
  exact (recode_congr e).eqTrans (recode_eq _ (delta_canonical _ _))

#print axioms identity_value
#print axioms operator_inverse

end LeanProofs.IPRA.Analysis.GaussianFillingAction
