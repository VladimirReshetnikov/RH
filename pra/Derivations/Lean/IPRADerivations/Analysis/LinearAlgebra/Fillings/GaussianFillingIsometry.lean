import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUnitary
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingIncreasingDelta

/-! # Isometries from lists of extended fillings

Reading the old selectors back from every extended filling separates
the source indices. Thus restricting the input columns of the target
action to this list gives an isometry whenever the component matrices
are unitary. No rank in the target enumeration is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianMatrixEnergy (squaredGain squaredGain_right_isometry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRightMapCode (table_eq_right_map)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at)
open SpreadOrthogonalProjector (gram subst_gram subst_adjoint)
open TerminalFillingProductAction (fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid
  increasingFilling subst_increasingFilling copiesColumns subst_copiesColumns
  decodedFilling subst_decodedFilling copied_identity_delta
  increasingFillings subst_increasingFillings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A a D d x Y U i j O m R : PTm n} {g : PTm 2}

def extensions (g : PTm 2) (x A a D d Y : PTm n) :=
  let i : PTm (n+1) := var 0
  let P := entry (Syn.shift Y) i
  Fm.all (lt i (Syn.shift (retainedFillingCount A a)) ⟶
    diagramRowValid (Syn.shift D) P (Syn.shift d) ⋏
    increasingFilling (Syn.shift D) P (Syn.shift d) ⋏
    copiesColumns g (Syn.shift x) (Syn.shift A) (Syn.shift a) (Syn.shift D) (Syn.shift d)
      (decodedFilling (Syn.shift A) (Syn.shift a) i) P)

def inclusion (A a D d Y U : PTm n) :=
  matrix D U d (increasingFillings D d) Y (retainedFillingCount D d) (retainedFillingCount A a)

ipra_subst extensions
ipra_subst inclusion

theorem extension_at (h : Γ ⊢[PRAAx] extensions g x A a D d Y)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A a)) :
    let P := entry Y i
    Γ ⊢[PRAAx] diagramRowValid D P d ⋏ increasingFilling D P d ⋏
      copiesColumns g x A a D d (decodedFilling A a i) P := by
  dsimp only
  ipra_elim h at i with [hi] using [extensions,subst_diagramRowValid,subst_entry,
    subst_increasingFilling,subst_copiesColumns,subst_decodedFilling,subst_retainedFillingCount]

theorem inclusion_at (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hv : Γ ⊢[PRAAx] extensions g x A a D d Y)
    (hu : Γ ⊢[PRAAx] unitaryInputs D U d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A a))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount A a)) :
    let b := retainedFillingCount D d
    let s := retainedFillingCount A a
    Γ ⊢[PRAAx] cell (matId s) i j ≐ cell (gram (inclusion A a D d Y U) b s) i j := by
  dsimp only
  have hp := extension_at hv hi
  have hq := extension_at hv hj
  have delta := copied_identity_delta hi hj hp.andE₂.andE₁ hq.andE₂.andE₁ hp.andE₂.andE₂ hq.andE₂.andE₂
  have id := identity_value D (grams D U d) (entry Y i) (entry Y j) d (gram_identities hu) hp.andE₁ hq.andE₁
  exact ipra_chain [matId_at _ _ _ hi hj, ← delta, ← id, ← matrix_at D (grams D U d) d Y Y hi hj,
    matrix_cross_gram_at D U U d Y Y hd hi hj hp.andE₁ hq.andE₁]

theorem inclusion_gram (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hv : Γ ⊢[PRAAx] extensions g x A a D d Y)
    (hu : Γ ⊢[PRAAx] unitaryInputs D U d) :
    Γ ⊢[PRAAx] gram (inclusion A a D d Y U) (retainedFillingCount D d) (retainedFillingCount A a) ≐
      matId (retainedFillingCount A a) := by
  refine Prf.eqSymm (table_eq_right_map _ _ _ _ _ _ _ ?_)
  unfold sameCells sameList
  ipra_enter [hi,hj] with [hd,hv,hu] using [subst_fillingValid,subst_extensions,subst_unitaryInputs,
    subst_inclusion,subst_retainedFillingCount,subst_matId,subst_adjoint,subst_rightMap]
  exact inclusion_at hd hv hu hi hj

theorem squaredGain_inclusion (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hv : Γ ⊢[PRAAx] extensions g x A a D d Y)
    (hu : Γ ⊢[PRAAx] unitaryInputs D U d)
    (h : Γ ⊢[PRAAx] squaredGain O m (retainedFillingCount D d) R) :
    let b := retainedFillingCount D d
    let s := retainedFillingCount A a
    Γ ⊢[PRAAx] squaredGain (rightMap O (inclusion A a D d Y U) m b s) m s R :=
  squaredGain_right_isometry (inclusion_gram hd hv hu) h

#print axioms subst_extensions
#print axioms subst_inclusion
#print axioms extension_at
#print axioms inclusion_at
#print axioms inclusion_gram
#print axioms squaredGain_inclusion

end LeanProofs.IPRA.Analysis.GaussianFillingAction
