import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSplitNeighborBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedSplitNeighborDeterminant

/-!
# Variable-Rank Coded Shell Bounds, Definiteness, and Isometry Boxes

Apply the column and Gram estimates in `GaussianShellBounds` and
`GaussianSplitNeighborBounds` to cyclotomic lattices and their split neighbors.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalHorner (qzero qmul ofGaussian subst_qzero subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianScalarColumnSelection (cell_congr)
open RationalSupMetric (numeratorOf)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta iterWidth iterModulus iterInvFrame iter_spec
   tower_dimension_eq tower_scale_eq)
open SpreadCodedKroneckerDeterminant
  (kron kron_isKron integerCells scalarCellsEqual_of_isKron gram_kron adjBlock adjBlock_gram adjPrimal)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit)
open SpreadCodedMatrixAlgebra (matScale matId canonicalCells rightMap_canonical subst_matId)
open SpreadCodedSplitNeighborDeterminant (tower_lattice_self_adjoint)
open SpreadCodedTowerHenselSeed
  (generalLattice generalLatticeInv towerLatticeInv general_lattice_inverse_pair
   qmul_naturalPoint_ofGaussian_oneCode point_naturalPoint point_ofGaussian_oneCode same_of_scalarCellsEqual
   same_congr_dim rightMap_scale_id_congr)
open SpreadMatrixTrace (same chain)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint gram subst_adjoint subst_gram)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Gram inverses and automorphism bounds for cyclotomic lattices -/

section TowerShellBounds

export GaussianKroneckerOperations (kron_canonical)

export GaussianIntegerCells (integerCells_congr_dim)

theorem general_lattice_inv_gram (P E : PTm 2) (L x : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all) :
    let w := iterWidth P E L x
    let q := iterModulus P E L x
    let N := two * w
    let A := generalLatticeInv P E L x
    let F := kron adjPrimal (iterInvFrame P E L x) (succ two) two q w
    let b := succ two * q
    Γ ⊢[PRAAx] same A (gram F b N) N N := by
  intro w q N A F b
  have hSpec := iter_spec P E L x hBases
  have hInvGram := hSpec.andE₂.andE₂.andE₂.andE₂.andE₁
  have hKronInv := kron_isKron (Γ := Γ) adjBlock (SpreadCodedCyclotomicGramInverse.iterInv P E L x) two two w w
  have hKronF := kron_isKron (Γ := Γ) adjPrimal (iterInvFrame P E L x) (succ two) two q w
  have hKronGram := gram_kron hKronF
  have hSc := scalarCellsEqual_of_isKron hKronInv hKronGram adjBlock_gram hInvGram
  exact same_of_scalarCellsEqual hSc (kron_canonical _ _ two two w w) (rightMap_canonical _ _ _ _ _)

theorem general_lattice_shell_bound (P E : PTm 2) (L x X : PTm n) (M i j : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * iterWidth P E L x) M)
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x))
    (hj : Γ ⊢[PRAAx] lt j M) :
    let K := generalLattice P E L x
    let A := generalLatticeInv P E L x
    let N := two * iterWidth P E L x
    let d := num 9239 * iterModulus P E L x
    let Q := rightMap (adjoint X N M) (rightMap K X N N M) M N M
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A i i) (cell Q j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hGram := general_lattice_inv_gram P E L x hBases
  exact coded_shell_entry_bound hPair.andE₁ hXcan hPair.andE₂.andE₂.andE₂.andE₁ hGram
    hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hi hj

theorem general_lattice_definite (P E : PTm 2) (L x X : PTm n) (M i j : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * iterWidth P E L x) M)
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * iterWidth P E L x) M)
        (rightMap (generalLattice P E L x) X (two * iterWidth P E L x) (two * iterWidth P E L x) M)
        M (two * iterWidth P E L x) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hGram := general_lattice_inv_gram P E L x hBases
  exact coded_gram_inv_definite hPair.andE₁ hXcan hPair.andE₂.andE₂.andE₂.andE₁ hGram
    hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hi hj hZero

theorem general_lattice_isometry_bound (P E : PTm 2) (L x X G : PTm n) (i j : PTm n)
    (hBases : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))).all)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hIso : Γ ⊢[PRAAx] same (pull (generalLattice P E L x) X (two * iterWidth P E L x)) G
      (two * iterWidth P E L x) (two * iterWidth P E L x))
    (hi : Γ ⊢[PRAAx] lt i (two * iterWidth P E L x))
    (hj : Γ ⊢[PRAAx] lt j (two * iterWidth P E L x)) :
    let A := generalLatticeInv P E L x
    let d := num 9239 * iterModulus P E L x
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A i i) (cell G j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hPair := general_lattice_inverse_pair (Γ := Γ) P E L x hBases
  have hGram := general_lattice_inv_gram P E L x hBases
  exact coded_isometry_entry_bound_of_gram_inv hPair.andE₁ hXcan hPair.andE₂.andE₂.andE₂.andE₁ hGram
    hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hi hj

theorem tower_lattice_inv_gram (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    let N := two * phi q
    let A := towerLatticeInv s e
    let F := kron adjPrimal (iterInvFrame bases (exponents towerAlpha towerBeta) (num 5) x0)
      (succ two) two (iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0)
      (iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0)
    let b := succ two * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0
    Γ ⊢[PRAAx] same A (gram F b N) N N := by
  intro q x0 N A F b
  have hN := tower_dimension_eq (Γ := Γ) s e
  have hGram0 := general_lattice_inv_gram (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  have hGram1 := same_congr_dim hN hN hGram0
  have hGramEq : Γ ⊢[PRAAx]
      gram F b (two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0) ≐ gram F b N := by
    ipra_congr (gram (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl F, .eqRefl b, hN]
      using [subst_gram]
  have hGramSame : Γ ⊢[PRAAx]
      same (gram F b (two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0)) (gram F b N) N N := by
    unfold same SpreadMatrixTrace.row
    ipra_enter [hi, hj] with [hGramEq]
    exact cell_congr hGramEq (.eqRefl _) (.eqRefl _)
  exact chain hGram1 hGramSame

theorem tower_lattice_inverse_pair_exact (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let x0 := pairT s e
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let N := two * phi q
    let d := num 9239 * q
    let F := kron adjPrimal (iterInvFrame bases (exponents towerAlpha towerBeta) (num 5) x0)
      (succ two) two (iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0)
      (iterWidth bases (exponents towerAlpha towerBeta) (num 5) x0)
    let b := succ two * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0
    Γ ⊢[PRAAx]
      le one d ⋏
      (integerCells K N ⋏
       (integerCells A N ⋏
        (same (adjoint K N N) K N N ⋏
         (same A (gram F b N) N N ⋏
          same (rightMap A K N N N) (matScale (naturalPoint d) (matId N) N N) N N)))) := by
  intro q x0 K A N d F b
  have hN := tower_dimension_eq (Γ := Γ) s e
  have hdFull := tower_scale_eq (Γ := Γ) s e
  have hPair := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) x0
    (bases_guard (Γ := Γ) (num 5) x0)
  have hNatD : Γ ⊢[PRAAx]
      naturalPoint (num 9239 * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0) ≐
        naturalPoint d := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [hdFull] using [subst_naturalPoint]
  have hdPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) hdFull hPair.andE₁
  have hIntK := integerCells_congr_dim hN hPair.andE₂.andE₁
  have hIntA := integerCells_congr_dim hN hPair.andE₂.andE₂.andE₁
  have hSAK := tower_lattice_self_adjoint (Γ := Γ) s e
  have hAGram := tower_lattice_inv_gram (Γ := Γ) s e
  have hAK := rightMap_scale_id_congr hNatD hN hPair.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI hdPos (.andI hIntK (.andI hIntA (.andI hSAK (.andI hAGram hAK))))

theorem tower_lattice_definite (s e X M i j : PTm n)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        (rightMap (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        M (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_gram_inv_definite hEx.andE₁ hXcan hEx.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hi hj hZero

theorem tower_lattice_isometry_bound (s e X G i j : PTm n)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) G
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let A := towerLatticeInv s e
    let d := num 9239 * q
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A i i) (cell G j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_isometry_entry_bound_of_gram_inv hEx.andE₁ hXcan hEx.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hi hj

theorem tower_lattice_integer_automorphism_box (s e U i j : PTm n)
    (hUcan : Γ ⊢[PRAAx] canonicalCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntU : Γ ⊢[PRAAx] integerCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx] same (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
      (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let d := num 9239 * q
    Γ ⊢[PRAAx]
      (cell A i i ≐ naturalPoint (natVal (cell A i i))) ⋏
      (cell K j j ≐ naturalPoint (natVal (cell K j j))) ⋏
      le (d * (zabs (numeratorOf (fstT (cell U i j))) * zabs (numeratorOf (fstT (cell U i j)))))
        (natVal (cell A i i) * natVal (cell K j j)) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact coded_integer_isometry_box hEx.andE₁ hUcan hEx.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hAuto
    hEx.andE₂.andE₂.andE₁ hEx.andE₂.andE₁ hIntU hi hj

end TowerShellBounds

/-! ## Split neighbors of the tower lattice -/

section SplitNeighborShellBounds

theorem tower_split_neighbor_definite (s e p k X M i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        (rightMap
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        M (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact split_neighbor_definite hEx.andE₁ (point_naturalPoint p) (point_ofGaussian_oneCode hp)
    (qmul_naturalPoint_ofGaussian_oneCode hp)
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hi hj hZero

theorem tower_split_neighbor_isometry_bound (s e p k X G0 i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIso : Γ ⊢[PRAAx]
      same
        (pull
          (pull (towerLattice s e)
            (diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k
              (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        G0 (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
    let A' := pull (towerLatticeInv s e) Sinv N
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G0 j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact split_neighbor_isometry_bound hEx.andE₁ (point_naturalPoint p) (point_ofGaussian_oneCode hp)
    (qmul_naturalPoint_ofGaussian_oneCode hp)
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hIso hi hj

end SplitNeighborShellBounds

#print axioms general_lattice_inv_gram
#print axioms tower_lattice_definite
#print axioms tower_lattice_integer_automorphism_box
#print axioms tower_split_neighbor_isometry_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds
