import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFactors

/-! The rectangular matrix of products of selected minors. Indexing
both sides by increasing fillings gives the square action matrix.
Keeping either list arbitrary allows for evaluation on marked rows. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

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

private def bodyMatrix : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  value (fstT x) (sndT x) (entry (fstT y) (var 0))
    (entry (fstT (sndT y)) (var 1)) (sndT (sndT y))

def matrix (D A d X Y r s : PTm n) :=
  table bodyMatrix r s (pairT (pairT D A) (pairT X (pairT Y d)))

ipra_subst matrix

def operator (D A d : PTm n) :=
  let L := increasingFillings D d
  let b := retainedFillingCount D d
  matrix D A d L L b b

ipra_subst operator

theorem matrix_at (D A d X Y : PTm n) {r s i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (matrix D A d X Y r s) i j ≐ value D A (entry X i) (entry Y j) d := by
  refine (table_lookup bodyMatrix r s _ i j hi hj).eqTrans ?_
  ipra_eval [bodyMatrix,subst_value,subst_entry]

theorem operator_at (D A d : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator D A d) i j ≐
      value D A (decodedFilling D d i) (decodedFilling D d j) d := by
  refine (matrix_at D A d _ _ hi hj).eqTrans ?_
  ipra_rw [increasing_filling_at D d i hi, increasing_filling_at D d j hj]

/-- Cauchy–Binet for two arbitrary lists of outer selections. Only
the intermediate list is required to be the increasing fillings. -/
theorem matrix_mul (D A B d X Y : PTm n) {r s i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hp : Γ ⊢[PRAAx] diagramRowValid D (entry X i) d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D (entry Y j) d) :
    let L := increasingFillings D d
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (matrix D (composition D A B d) d X Y r s) i j ≐
      cell (rightMap (matrix D A d X L r b) (matrix D B d L Y b s) r b s) i j := by
  intro L b
  refine (matrix_at D _ d X Y hi hj).eqTrans ((value_composition D A B _ _ d).eqTrans ?_)
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
  refine compact_dot _ _ _ _ _ _ _ (valid D A B _ _ hp hq) (count _ _ _ _ _ _) ?_
  unfold compactFactors L b
  ipra_enter [hu] with [hi,hj] using [subst_compactLeft,subst_compactRight,subst_records,
    subst_matrix,subst_increasingFillings,subst_retainedFillingCount,subst_cell,subst_entry]
  ipra_scope u sh Δ shifting [D,A,B,X,Y,d,i,j]
  refine .andI ((left_value D' A' B' (entry X' i') (entry Y' j') hu).eqTrans
      (Prf.eqTrans ?_ (matrix_at _ _ _ _ _ hi hu).eqSymm))
    ((right_value D' A' B' (entry X' i') (entry Y' j') hu).eqTrans
      (Prf.eqTrans ?_ (matrix_at _ _ _ _ _ hu hj).eqSymm))
  · ipra_rw [increasing_filling_at D' d' u hu]
  · ipra_rw [increasing_filling_at D' d' u hu]

theorem increasing_valid (D d : PTm n) {i : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] diagramRowValid D (entry (increasingFillings D d) i) d := by
  ipra_rw [increasing_filling_at D d i hi]
  exact decoded_valid D d i hd

theorem operator_mul (D A B d : PTm n) {i j : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (operator D (composition D A B d) d) i j ≐
      cell (rightMap (operator D A d) (operator D B d) b b b) i j :=
  matrix_mul D A B d _ _ hi hj (increasing_valid D d hd hi) (increasing_valid D d hd hj)

#print axioms matrix_mul
#print axioms operator_mul

end LeanProofs.IPRA.Analysis.GaussianFillingAction
