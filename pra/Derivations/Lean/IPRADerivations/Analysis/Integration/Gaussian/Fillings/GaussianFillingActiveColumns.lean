import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingRestrictedNode
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbeddedColumns

/-! # Active signed coordinates of the rectangular filling action

A fixed permutation chooses the complex coordinates before conjugation
and scaling. Only the first N columns in each permuted block affect the
filling matrix. The radial factor can still see the remaining coordinates
through the total squared radius. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.GaussianFillingNode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList subst_sameCells)
open LeanProofs.IPRA.PairedSum (fstB inst2_fstB)
open GaussianConjugateScale (scaledPoint scaledCode subst_coordinateCode)
open GaussianFillingAction (coordinateIndex subst_coordinateIndex assignedDimensions
  subst_assignedDimensions assigned_dimension_at byGroup subst_byGroup byGroup_at dimensions
  radialScalar subst_radialScalar)
open GaussianFillingBlocks (groups subst_groups groups_at)
open GaussianFillingCoordinateEnergy (matrices subst_matrices matrix_cell subst_scaledPoint)
open GaussianFillingExtension (aligned embedded embedded_matrix_eq sameFirstColumns)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianSignedNodes (step subst_step coordinateCode denominator)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open SpreadColumnBasis.Short (heights)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g σ : PTm 2}
  {A D d M W t N m v z u k i j y : PTm n}

def activeIndex (perm : PTm 2) (M m v k i j : PTm n) :=
  inst2 perm (coordinateIndex (groups M m) k i j) v

def activeRow (perm : PTm 2) (M m N v z u k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let a := activeIndex perm (Syn.shift M) (Syn.shift m) (Syn.shift v) (Syn.shift k) (Syn.shift i) (var 0)
    coordinateCode a (Syn.shift z) ≐ coordinateCode a (Syn.shift u))

def activeBlock (perm : PTm 2) (M m N v z u k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ activeRow perm (Syn.shift M) (Syn.shift m) (Syn.shift N)
    (Syn.shift v) (Syn.shift z) (Syn.shift u) (Syn.shift k) (var 0))

def sameActive (perm : PTm 2) (M m N v z u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ activeBlock perm (Syn.shift M) (Syn.shift m) (Syn.shift N)
    (Syn.shift v) (Syn.shift z) (Syn.shift u) (var 0))

ipra_subst activeIndex
ipra_subst activeRow [subst_coordinateCode]
ipra_subst activeBlock
ipra_subst sameActive

theorem active_at (eq : Γ ⊢[PRAAx] sameActive σ M m N v z u)
    (hk : Γ ⊢[PRAAx] lt k M) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j N) :
    let a := activeIndex σ M m v k i j
    Γ ⊢[PRAAx] coordinateCode a z ≐ coordinateCode a u := by
  dsimp only
  ipra_elim eq at k with [hk] using [sameActive,subst_activeBlock]
    at i with [hi] using [activeBlock,subst_activeRow]
    at j with [hj] using [activeRow,subst_coordinateCode,subst_activeIndex]

theorem active_cell (σ : PTm 2) (v B E z : PTm n)
    (hk : Γ ⊢[PRAAx] lt k M) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (entry (matrices (fstB σ) (groups M m) M v B E z) k) i j ≐
      scaledPoint (fstT v) B (activeIndex σ M m v k i j) E z := by
  have dim := (groups_at m hk).eqSymm
  refine (matrix_cell (fstB σ) v B E z hk (lt_congr (.eqRefl _) dim hi)
    (lt_congr (.eqRefl _) dim hj)).eqTrans ?_
  rw [inst2_fstB]
  ipra_rw [fst_pair] using [subst_scaledPoint,subst_inst2]

private theorem scaled_eq (v B E i : PTm n) (hs : Γ ⊢[PRAAx] step z ≐ step u)
    (eq : Γ ⊢[PRAAx] coordinateCode i z ≐ coordinateCode i u) :
    Γ ⊢[PRAAx] scaledPoint v B i E z ≐ scaledPoint v B i E u := by
  unfold scaledPoint scaledCode denominator
  ipra_rw [eq,hs] using [GaussianRationalHorner.subst_ofGaussian,
    ComplexLogarithmRemainder.subst_mul,GaussianRationalReciprocal.subst_conjugate]

theorem active_cells (B E : PTm n) (h : Γ ⊢[PRAAx] le N m)
    (hs : Γ ⊢[PRAAx] step z ≐ step u) (eq : Γ ⊢[PRAAx] sameActive σ M m N v z u)
    (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] sameCells (entry (matrices (fstB σ) (groups M m) M v B E z) k)
      (entry (matrices (fstB σ) (groups M m) M v B E u) k) m N := by
  unfold sameCells sameList
  ipra_enter [hi,hj] with [h,hs,eq,hk] using [subst_step,subst_sameActive,
    subst_matrices,subst_groups,subst_entry]
  ipra_scope [i,j] sh Δ shifting [B,E,v,z,u]
  have col := lt_of_lt_of_le hj h
  have e := scaled_eq (fstT v') B' E' _ hs (active_at eq hk hi hj)
  exact (active_cell σ v' B' E' z' hk hi col).eqTrans
    (e.eqTrans (active_cell σ v' B' E' u' hk hi col).eqSymm)

theorem active_byGroup (B E : PTm n) (h : Γ ⊢[PRAAx] le N m)
    (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M m) d y)
    (hs : Γ ⊢[PRAAx] step z ≐ step u) (eq : Γ ⊢[PRAAx] sameActive σ M m N v z u) :
    let X := fun w => byGroup g (matrices (fstB σ) (groups M m) M v B E w) d y
    Γ ⊢[PRAAx] sameFirstColumns D (X z) (X u) d N := by
  dsimp only
  unfold sameFirstColumns
  ipra_enter [ht] with [h,c,a,hs,eq] using [subst_covers,subst_assignedDimensions,subst_step,
    subst_sameActive,subst_groups,subst_byGroup,subst_matrices,subst_entry,subst_sameCells]
  ipra_scope t sh Δ shifting [y,M,m,v,B,E,z,u]
  ipra_specialize c at (var 0) as hk with [ht] using [covers,subst_inst2]
  let X := fun w => matrices (fstB σ) (groups M' m') M' v' B' E' w
  ipra_rw [byGroup_at g (X z') y' ht,byGroup_at g (X u') y' ht,
    assigned_dimension_at a ht,groups_at m' hk] using [subst_sameCells]
  exact active_cells B' E' h hs eq hk

/-- No equality of the dummy coordinates or of the total radius is required. -/
theorem restricted_matrix_eq (B E : PTm n) (h : Γ ⊢[PRAAx] le N m)
    (ha : Γ ⊢[PRAAx] fillingValid A (M*W)) (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (src : Γ ⊢[PRAAx] dimensions A (M*W) N) (tgt : Γ ⊢[PRAAx] heights D (M*W) N)
    (align : Γ ⊢[PRAAx] aligned A D M W t)
    (c : Γ ⊢[PRAAx] covers g (M*W) M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M m) (M*W) y)
    (hs : Γ ⊢[PRAAx] step z ≐ step u) (eq : Γ ⊢[PRAAx] sameActive σ M m N v z u) :
    let d := M*W
    let X := fun w => byGroup g (matrices (fstB σ) (groups M m) M v B E w) d y
    let L := increasingFillings D d
    let Y := embedded A D M W t
    let r := retainedFillingCount D d
    let s := retainedFillingCount A d
    Γ ⊢[PRAAx] GaussianFillingAction.matrix D (X z) d L Y r s ≐
      GaussianFillingAction.matrix D (X u) d L Y r s :=
  embedded_matrix_eq ha hd src tgt align (active_byGroup B E h c a hs eq)

private theorem scale_eq (d L p r s : PTm n) {X Y S T Q R : PTm n}
    (he : Γ ⊢[PRAAx] S ≐ T) (hd : Γ ⊢[PRAAx] Q ≐ R) (hx : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] matScale (radialScalar D d L S Q p) X r s ≐ matScale (radialScalar D d L T R p) Y r s := by
  ipra_rw [he,hd,hx] using [subst_matScale,subst_radialScalar]

/-- The whole restricted node is unchanged when the squared radius also agrees. -/
theorem restricted_eq (B E L p : PTm n) (h : Γ ⊢[PRAAx] le N m)
    (ha : Γ ⊢[PRAAx] fillingValid A (M*W)) (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (src : Γ ⊢[PRAAx] dimensions A (M*W) N) (tgt : Γ ⊢[PRAAx] heights D (M*W) N)
    (align : Γ ⊢[PRAAx] aligned A D M W t)
    (c : Γ ⊢[PRAAx] covers g (M*W) M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M m) (M*W) y)
    (hs : Γ ⊢[PRAAx] step z ≐ step u) (eq : Γ ⊢[PRAAx] sameActive σ M m N v z u)
    (radius : Γ ⊢[PRAAx] energy (groups M m) M z ≐ energy (groups M m) M u) :
    let d := M*W
    let Y := embedded A D M W t
    let s := retainedFillingCount A d
    Γ ⊢[PRAAx] restricted g σ D (groups M m) d M y v B E L p z Y s ≐
      restricted g σ D (groups M m) d M y v B E L p u Y s := by
  dsimp only [restricted]
  have den := congrMul (.eqRefl E) hs
  have div : Γ ⊢[PRAAx] divisor E z ≐ divisor E u := congrMul den den
  exact scale_eq (M*W) L p _ _ radius div (restricted_matrix_eq B E h ha hd src tgt align c a hs eq)

#print axioms subst_activeIndex
#print axioms subst_activeRow
#print axioms subst_activeBlock
#print axioms subst_sameActive
#print axioms active_at
#print axioms active_cell
#print axioms scaled_eq
#print axioms active_cells
#print axioms active_byGroup
#print axioms restricted_matrix_eq
#print axioms scale_eq
#print axioms restricted_eq

end LeanProofs.IPRA.Analysis.GaussianFillingNode
