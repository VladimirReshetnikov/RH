import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelPowers
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagIntegral
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagInvariant

/-! # The integral change of variables between flag coefficient tables

A relabelling of the variables sends every coefficient column into
the integer span of the old columns. Multiple exponents can land
in one column. The reverse inclusion needs its own relabelling. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect canonicalCells_of_integerRect)
open GaussianKroneckerPowers (relabelMatrix subst_relabelMatrix relabelAction relabel_integer
  relabelValues subst_relabelValues relabel_coefficients)
open GaussianPowerColumn (subst_powerColumn)
open GaussianRationalHorner (subst_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same chain)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount retained_count_of_shape sameColumnShape subst_sameColumnShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M N d ρ : PTm n}

def labelTransfer (ρ D E d N : PTm n) :=
  relabelMatrix ρ (diagramRadix D d) (diagramRadix E d) N (succ (flagDegree E d)) (succ (flagDegree D d))

ipra_subst labelTransfer

theorem labelTransfer_integer (ρ D E d N : PTm n) :
    Γ ⊢[PRAAx] integerRect (labelTransfer ρ D E d N) (succ (flagDegree E d)) (succ (flagDegree D d)) :=
  relabel_integer _ _ _ _ _ _

theorem flag_relabel (hd : Γ ⊢[PRAAx] fillingValid D d) (he : Γ ⊢[PRAAx] fillingValid E d)
    (hs : Γ ⊢[PRAAx] sameColumnShape D E d) (hc : Γ ⊢[PRAAx] columns D d ≐ columns E d)
    (l : Γ ⊢[PRAAx] labelMap ρ D E d)
    (x : Γ ⊢[PRAAx] labelBounds D d M) (y : Γ ⊢[PRAAx] labelBounds E d N) :
    let m := retainedFillingCount D d
    let r := succ (flagDegree D d)
    Γ ⊢[PRAAx] same (flagTable D d)
      (rightMap (flagTable E d) (labelTransfer ρ D E d N) m (succ (flagDegree E d)) r) m r := by
  refine relabel_coefficients (canonicalCells_of_integerRect (flag_integer D d)) ?_
  unfold relabelAction
  ipra_enter [_hz] with [hd,he,hs,hc,l,x,y] using [subst_fillingValid,subst_labelBounds,
    subst_sameColumnShape,subst_columns,subst_labelMap,subst_canonical,subst_same,subst_powerColumn,
    subst_monomialColumn,subst_relabelValues,subst_diagramRadix,subst_retainedFillingCount,
    subst_flagDegree,subst_flagTable,subst_rightMap]
  ipra_scope z sh Δ shifting [ρ,D,d,N]
  refine chain (flag_power z hd x) (chain (label_samples _ z hd hs hc l x y) ?_)
  ipra_rw [retained_count_of_shape _ _ _ hs] using [subst_same,subst_rightMap]
  exact flag_in_span (relabelValues ρ' (diagramRadix D' d') z N') he y

#print axioms subst_labelTransfer
#print axioms labelTransfer_integer
#print axioms flag_relabel

end LeanProofs.IPRA.Analysis.GaussianFillingAction
