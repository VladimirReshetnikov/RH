import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagInvariant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupValues
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionMinimal

/-! # Characterizing the flag subspace by its generating orbit

A matrix fixing the flag vector at every family of group matrices
fixes all the coefficient columns in combination, hence the range
of the projection. Only the univariate power curve is needed for
this direction. No rank or invertibility assumption is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPowerColumn (powerColumn fixesColumns absorbs_onto)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same subst_same chain pre flip)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)
open TerminalNullFrame.MinorSubst (powerVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y P : PTm n} {g : PTm 2}

def fixesOrbit (g : PTm 2) (P D d y : PTm n) :=
  let r := retainedFillingCount (Syn.shift D) (Syn.shift d)
  let v := vector (Syn.shift D) (byGroup g (var 0) (Syn.shift d) (Syn.shift y)) (Syn.shift d)
  Fm.all (same (rightMap (Syn.shift P) v r r one) v r one)

ipra_subst fixesOrbit [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,subst_vector,
  subst_retainedFillingCount,subst_byGroup]

theorem fixesOrbit_at (A : PTm n) (e : Γ ⊢[PRAAx] fixesOrbit g P D d y) :
    let r := retainedFillingCount D d
    let V := vector D (byGroup g A d y) d
    Γ ⊢[PRAAx] same (rightMap P V r r one) V r one := by
  dsimp only
  ipra_elim e at A using [fixesOrbit,subst_same,subst_rightMap,subst_vector,subst_byGroup,subst_retainedFillingCount]

theorem flag_fixes_orbit (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] fixesOrbit g (flagProjection (labelled g D E d M y) d) D d y := by
  refine .allI ?_
  have hd' := hd.shift
  have c' := c.shift
  have h' := h.shift
  simp only [Fm.shift,Syn.shift,subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_labelled,subst_flagProjection] at hd' c' h' ⊢
  exact orbit_fixed (var 0) hd' c' h'

theorem fixes_flag_power (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (e : Γ ⊢[PRAAx] fixesOrbit g P D d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let W := succ (flagDegree L d)
    let v := rightMap (flagTable L d) (powerColumn z W) r W one
    Γ ⊢[PRAAx] same (rightMap P v r r one) v r one := by
  dsimp only
  have a := labelled_power z hd c h
  have count := labelled_count (Γ := Γ) g D E d M y
  ipra_rw [count] at a using [subst_same,subst_rightMap]
  ipra_rw [count] using [subst_same,subst_rightMap]
  have b := chain a (labelled_group_values _ c h)
  exact chain (pre _ _ b) (chain (fixesOrbit_at _ e) (flip b))

theorem fixes_flag_columns (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (e : Γ ⊢[PRAAx] fixesOrbit g P D d y) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] fixesColumns P (flagTable L d) (retainedFillingCount L d) (succ (flagDegree L d)) := by
  dsimp only
  refine .allI ?_
  have hd' := hd.shift
  have c' := c.shift
  have h' := h.shift
  have e' := e.shift
  simp only [Fm.shift,Syn.shift,subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_labelled,subst_retainedFillingCount,subst_flagTable,subst_flagDegree,PTm.subst_succ,
    subst_fixesOrbit] at hd' c' h' e' ⊢
  exact fixes_flag_power (var 0) hd' c' h' e'

theorem flag_minimal (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (e : Γ ⊢[PRAAx] fixesOrbit g P D d y) :
    let r := retainedFillingCount D d
    let Q := flagProjection (labelled g D E d M y) d
    Γ ⊢[PRAAx] same (rightMap P Q r r r) Q r r := by
  intro r Q
  have a := absorbs_onto (fixes_flag_columns hd c h e)
  change Γ ⊢[PRAAx] same (rightMap P Q _ _ _) Q _ _ at a
  ipra_rw [labelled_count g D E d M y] at a using [subst_same,subst_rightMap]
  exact a

#print axioms fixesOrbit_at
#print axioms flag_fixes_orbit
#print axioms fixes_flag_power
#print axioms fixes_flag_columns
#print axioms flag_minimal

end LeanProofs.IPRA.Analysis.GaussianFillingAction
