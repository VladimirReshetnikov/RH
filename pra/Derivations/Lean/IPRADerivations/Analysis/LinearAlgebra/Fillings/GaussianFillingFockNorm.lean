import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFockScalar
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedNonzero
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFactorialNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAxisColumn
import IPRADerivations.Core.OrderTactics

/-! # The positive factorial norm at the initial filling

The integer on the projected column is a diagonal entry of the
weighted Gram matrix. It is a sum of natural squares with strictly
positive weights on the support. The sample at the identity ensures
that the relevant coefficient row cannot vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero ne_zero_of_one_le)
open GaussianFillingExtension (fits)
open GaussianIntegerCells (integerRect_at canonicalCells_of_integerRect)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianSimpleEigenvalue (apply_axis_canonical)
open SpreadMassFibers (covers subst_covers)
open TerminalDiagramRadix (diagramDegree subst_diagramDegree)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y H j e : PTm n} {g : PTm 2}

def rowNorm (L d N j H : PTm n) :=
  let t := diagramDegree L d
  GaussianFactorialNorm.norm (succ t) N t (flagBuffer L d H) j (succ H)

def fockMultiplier (g : PTm 2) (D E d M y : PTm n) :=
  let L := labelled g D E d M y
  let N := coordinateCount E M
  rowNorm L d N (seedIndex D d) (fockHorizon L d N)

ipra_subst rowNorm [GaussianFactorialNorm.subst_norm]
ipra_subst fockMultiplier

theorem fockScalar_eq (g : PTm 2) (E M y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] fockScalar g D E d M y ≐ naturalPoint (fockMultiplier g D E d M y) := by
  have hi := (seedIndex_spec hd fit).andE₁
  let L := labelled g D E d M y
  let N := coordinateCount E M
  let H := fockHorizon L d N
  exact (apply_axis_canonical (canonicalCells_of_integerRect (fock_integer_matrix g D E d M y H))
    (seed_axis hd fit) hi hi).eqTrans
      (GaussianFactorialNorm.gram_at _ _ _ (buffer_integer g D E d M y H) hi)

theorem rowNorm_zero (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d))
    (z : Γ ⊢[PRAAx] rowNorm (labelled g D E d M y) d (coordinateCount E M) j H ≐ zero)
    (he : Γ ⊢[PRAAx] lt e (succ H)) :
    Γ ⊢[PRAAx] cell (flagBuffer (labelled g D E d M y) d H) j e ≐ qzero := by
  ipra_cases eq_or_ne (cell (flagBuffer (labelled g D E d M y) d H) j e) qzero
    as [off,live] with [hd,c,h,hj,z,he]
  · exact off
  · have pos := GaussianFactorialNorm.term_positive he
      (integerRect_at (buffer_integer g D E d M y H) hj he) live (labelled_support hd c h hj he live)
    exact .botE _ ((ne_zero_of_one_le pos).impE z)

theorem fockMultiplier_positive (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    Γ ⊢[PRAAx] le one (fockMultiplier g D E d M y) := by
  let L := labelled g D E d M y
  let N := coordinateCount E M
  let H := fockHorizon L d N
  have size : Γ ⊢[PRAAx] le (flagDegree L d) H := le_add_right _ _
  have hj := (seedIndex_spec hd fit).andE₁
  refine one_le_of_ne_zero (.impI ((labelled_seed_nonzero hd fit c h init size).wk.impE ?_))
  have z : (fockMultiplier g D E d M y ≐ zero) :: Γ ⊢[PRAAx]
      rowNorm L d N (seedIndex D d) H ≐ zero := Prf.hyp0
  ipra_enter [he] with [z,hj := hj.wk,hd := hd.wk,c := c.wk,h := h.wk] using [H,L,N,subst_cell,
    subst_flagBuffer,subst_labelled,subst_seedIndex,subst_fockHorizon,subst_rowNorm,
    subst_retainedFillingCount,subst_fillingValid,subst_covers,subst_assignedDimensions,
    subst_coordinateCount,subst_qzero]
  exact rowNorm_zero hd c h hj z he

#print axioms subst_rowNorm
#print axioms subst_fockMultiplier
#print axioms fockScalar_eq
#print axioms rowNorm_zero
#print axioms fockMultiplier_positive

end LeanProofs.IPRA.Analysis.GaussianFillingAction
