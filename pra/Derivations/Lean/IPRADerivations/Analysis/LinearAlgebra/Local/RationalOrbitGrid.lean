import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitDilation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedCutoff
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormGrid

/-! # Selected columns in a translated grid

Each digit line agrees with an integral affine line on the grid.
The affine line supplies the extra endpoint used by the variation
bound, without wrapping the digits at the edge of the grid. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalAffineDeterminant (base digit_line integer_column integer_translate translate)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (isRatAlg stdCol)

def orbitGrid (E e d D C t Z A : PTm 1) : PTm 2 :=
  let y := (var 1 : PTm 2)
  let m := inst1 d y
  let X := RationalDigitColumns.column m (inst1 A y) (var 0)
  orbitBit (inst1 E y) (inst1 e y) m (inst1 D y) (inst1 C y) (inst1 t y)
    (matSub X (inst1 Z y) m one)

theorem orbitGrid_at (E e d D C t Z A v : PTm 1) :
    inst2 (orbitGrid E e d D C t Z A) v (var 0) =
      orbitBit E e d D C t (matSub (RationalDigitColumns.column d A v) Z d one) := by
  simp only [orbitGrid,inst2,subst_orbitBit,subst_matSub,RationalDigitColumns.subst_column,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem orbit_regular {M : PRAModel} {x : M.V} {E e d Z A : PTm 1} (D C t : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hZ : integerRect Z d one ∈ theory M x)
    (hd : le one d ∈ theory M x) (ha : le one A ∈ theory M x) :
    ResidueGrid.regular M x (orbitGrid E e d D C t Z A) A d (orbitCost d D C) := by
  intro i hi u _
  let P := matSub (base A d i u) Z d one
  have hp : integerRect P d one ∈ theory M x := by
    ipra_derive [hZ]
    exact integer_translate (RationalDigitColumns.integer _ _ _) hZ
  have hq := ipra_fact [hi] => RationalNegacyclic.integer_standard hi
  refine ⟨orbitOn E e d D C t P (stdCol d i),orbit_variation_at D C t A basis ie hp hq hd,?_⟩
  intro v _ same
  rw [orbitGrid_at,orbitOn_at]
  ipra_derive [alg,basis,ie,hp,hq,hZ,line := digit_line ha hi same]
  exact orbitBit_congr D C t alg basis ie (integer_translate (RationalDigitColumns.integer _ _ _) hZ)
    (integer_column _ hp hq) (translate Z line)

#print axioms orbitGrid_at
#print axioms orbit_regular

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
