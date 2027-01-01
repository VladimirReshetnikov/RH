import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingNodeGrid
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbeddedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSumRight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapScaleCode

/-! # Rectangular filling actions on a signed Gaussian grid

Use the same normalization and the same permuted coordinates at
every word. Only the list of input fillings changes. The embedding
can therefore pass through a sum over any number of words. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.GaussianFillingNode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.PairedSum (fstB)
open GaussianFillingAction (byGroup subst_byGroup operator radialScalar
  subst_radialScalar)
open GaussianFillingCoordinateEnergy (matrices subst_matrices)
open GaussianFillingExtension (aligned subst_aligned fits subst_fits embedded subst_embedded
  embedding subst_embedding operator_embedding)
open GaussianMatrixEnergy (eachRightMap)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianSignedNodes (data subst_data)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open SpreadMatrixTrace (subst_same)
open private of_code from IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
open TerminalFillingDiagramRows (increasingFillings subst_increasingFillings)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D M W t : PTm n}

def restricted (g perm : PTm 2) (D F d M y v B E L p z Y s : PTm n) :=
  let m := retainedFillingCount D d
  let X := byGroup g (matrices (fstB perm) F M v B E z) d y
  let c := radialScalar D d L (energy F M z) (divisor E z) p
  matScale c (GaussianFillingAction.matrix D X d (increasingFillings D d) Y m s) m s

ipra_subst restricted [GaussianFillingAction.subst_matrix]

def restrictedParameters (D F d M y v B E L p w C Y s : PTm n) :=
  pairVector 13 ![D,F,d,M,y,v,B,E,L,p,w,C,Y,s]

ipra_subst restrictedParameters [pairVector]

private def restrictedTerm (g perm : PTm 2) : PTm 15 :=
  restricted g perm (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    (var 9) (var 10) (data (var 11) (var 0) one (var 12)) (var 13) (var 14)

def restrictedBody (g perm : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 13 (var 1))) (restrictedTerm g perm)

theorem restricted_at (g σ : PTm 2) (D F d M y v B E L p w C Y s i : PTm n) :
    Γ ⊢[PRAAx] inst2 (restrictedBody g σ) i (restrictedParameters D F d M y v B E L p w C Y s) ≐
      restricted g σ D F d M y v B E L p (data w i one C) Y s := by
  refine (subst_pairVector_eq (k := 13) (restrictedTerm g σ) i ![D,F,d,M,y,v,B,E,L,p,w,C,Y,s]).eqTrans ?_
  simp only [restrictedTerm,subst_restricted,subst_data,InductTactics.subst_one,Syn.subst_var,Matrix.cons_val]
  with_reducible exact .eqRefl _

theorem matrix_embedding (g σ : PTm 2) (F y v B E L p z : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A (M*W)) (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (fit : Γ ⊢[PRAAx] fits D (M*W)) (align : Γ ⊢[PRAAx] aligned A D M W t) :
    let d := M*W
    let m := retainedFillingCount D d
    let s := retainedFillingCount A d
    Γ ⊢[PRAAx] rightMap (matrix g σ D F d M y v B E L p z) (embedding A D M W t) m m s ≐
      restricted g σ D F d M y v B E L p z (embedded A D M W t) s := by
  intro d m s
  let X := byGroup g (matrices (fstB σ) F M v B E z) d y
  let c := radialScalar D d L (energy F M z) (divisor E z) p
  refine (GaussianRightMapCode.scale_left c (operator D X d) (embedding A D M W t) m m s).eqTrans ?_
  ipra_rw [operator_embedding X ha hd fit align] using [subst_matScale]

theorem each_embedding (g σ : PTm 2) (F y v B E L p w C N : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A (M*W)) (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (fit : Γ ⊢[PRAAx] fits D (M*W)) (align : Γ ⊢[PRAAx] aligned A D M W t) :
    let d := M*W
    let m := retainedFillingCount D d
    let s := retainedFillingCount A d
    let Y := embedded A D M W t
    Γ ⊢[PRAAx] eachRightMap (matrixBody g σ) (restrictedBody g σ) N
      (parameters D F d M y v B E L p w C) (restrictedParameters D F d M y v B E L p w C Y s)
      (embedding A D M W t) m m s := by
  dsimp only
  unfold eachRightMap
  ipra_enter [_hi] with [ha,hd,fit,align] using [subst_fillingValid,subst_fits,subst_aligned,
    subst_parameters,subst_restrictedParameters,subst_embedded,subst_embedding,subst_retainedFillingCount,
    subst_same,subst_rightMap,subst_inst2]
  ipra_scope i sh Δ shifting [A,D,F,M,W,t,y,v,B,E,L,p,w,C]
  let d := M'*W'
  let Y := embedded A' D' M' W' t'
  let s := retainedFillingCount A' d
  let m := retainedFillingCount D' d
  have left := GaussianRightMapCode.right_map_congr m m s
    (matrix_at (Γ := Δ) g σ D' F' d M' y' v' B' E' L' p' w' C' i) (.eqRefl (embedding A' D' M' W' t'))
  have e := matrix_embedding g σ F' y' v' B' E' L' p' (data w' i one C') ha hd fit align
  have right := restricted_at (Γ := Δ) g σ D' F' d M' y' v' B' E' L' p' w' C' Y s i
  exact of_code (left.eqTrans (e.eqTrans right.eqSymm))

#print axioms subst_restricted
#print axioms subst_restrictedParameters
#print axioms restricted_at
#print axioms matrix_embedding
#print axioms each_embedding

end LeanProofs.IPRA.Analysis.GaussianFillingNode
