import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCongruence
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianUnitaryGain

/-! # Unitary changes of coordinates on increasing fillings

A unitary at each diagram column induces a unitary on the retained
fillings. The hypothesis tests Gaussian values of the Gram entries.
The induced Gram matrix equals the generated identity table as a code,
so a squared operator bound survives rotation in either direction. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianMatrixEnergy (squaredGain subst_squaredGain squaredGain_of_unit_gram
  squaredGain_of_right_unitary squaredGain_right_isometry)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRightMapCode (table_eq_right_map)
open RationalGaussianEmbedding (scalarOne)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at matId_identityCells)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A B U d k q : PTm n}

def unitaryInputs (D U d : PTm n) := Fm.all
  (lt (var 0) (Syn.shift d) ⟶
    let m := dimension (entry (Syn.shift D) (var 0))
    identityCells (gram (entry (Syn.shift U) (var 0)) m m) m)

ipra_subst unitaryInputs

theorem unitary_at (u : Γ ⊢[PRAAx] unitaryInputs D U d) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] identityCells (gram (entry U k) m m) m := by
  dsimp only
  ipra_elim u at k with [hk] using [unitaryInputs,subst_identityCells,subst_gram,subst_dimension,subst_entry]

theorem gram_identities (u : Γ ⊢[PRAAx] unitaryInputs D U d) :
    Γ ⊢[PRAAx] identities D (grams D U d) d := by
  unfold identities
  ipra_enter [hk] with [u] using [subst_unitaryInputs,subst_grams]
  ipra_scope k sh Δ shifting [D,U]
  ipra_rw [grams_at D' U' hk] using [subst_identityCells]
  exact unitary_at u hk

theorem operator_identity_code (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] identities D A d) :
    Γ ⊢[PRAAx] operator D A d ≐ matId (retainedFillingCount D d) := by
  ipra_table_ext [hi,hj] with [hd,h] using [subst_fillingValid,subst_identities,
    subst_retainedFillingCount,subst_operator,subst_matId]
  exact (operator_identity _ _ _ hd h hi hj).eqTrans (matId_at _ _ _ hi hj).eqSymm

theorem operator_unitary (hd : Γ ⊢[PRAAx] fillingValid D d)
    (u : Γ ⊢[PRAAx] unitaryInputs D U d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] gram (operator D U d) b b ≐ matId b :=
  (operator_gram U hd).eqSymm.eqTrans (operator_identity_code hd (gram_identities u))

theorem operator_unitary_cells (hd : Γ ⊢[PRAAx] fillingValid D d)
    (u : Γ ⊢[PRAAx] unitaryInputs D U d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] identityCells (gram (operator D U d) b b) b := by
  dsimp only
  ipra_rw [operator_unitary hd u] using [subst_identityCells]
  exact matId_identityCells _

theorem squaredGain_operator_unitary (hd : Γ ⊢[PRAAx] fillingValid D d)
    (u : Γ ⊢[PRAAx] unitaryInputs D U d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D U d) b b scalarOne :=
  squaredGain_of_unit_gram (operator_unitary hd u)

theorem operator_mul_code (A B : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] operator D (composition D A B d) d ≐
      rightMap (operator D A d) (operator D B d) b b b := by
  dsimp only
  refine table_eq_right_map _ _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [hd] using [subst_fillingValid,subst_retainedFillingCount,
    subst_operator,subst_rightMap,subst_composition]
  exact operator_mul _ _ _ _ hd hi hj

theorem operator_equal_code (hd : Γ ⊢[PRAAx] fillingValid D d)
    (e : Γ ⊢[PRAAx] sameValues D A B d) :
    Γ ⊢[PRAAx] operator D A d ≐ operator D B d := by
  ipra_table_ext [hi,hj] with [hd,e] using [subst_fillingValid,subst_sameValues,
    subst_retainedFillingCount,subst_operator]
  exact operator_equal hd e hi hj

theorem squaredGain_rotated_operator (hd : Γ ⊢[PRAAx] fillingValid D d)
    (u : Γ ⊢[PRAAx] unitaryInputs D U d)
    (h : let b := retainedFillingCount D d
         Γ ⊢[PRAAx] squaredGain (operator D A d) b b q) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D (composition D A U d) d) b b q := by
  dsimp only
  ipra_rw [operator_mul_code A U hd] using [subst_squaredGain]
  exact squaredGain_right_isometry (operator_unitary hd u) h

theorem squaredGain_of_rotated_operator (hd : Γ ⊢[PRAAx] fillingValid D d)
    (u : Γ ⊢[PRAAx] unitaryInputs D U d)
    (h : let b := retainedFillingCount D d
         Γ ⊢[PRAAx] squaredGain (operator D (composition D A U d) d) b b q) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) b b q := by
  dsimp only at h
  ipra_rw [operator_mul_code A U hd] at h using [subst_squaredGain]
  exact squaredGain_of_right_unitary (operator_unitary hd u) h

/-- A directly computed rotation only has to realize the same Gaussian values. -/
theorem squaredGain_of_rotation (hd : Γ ⊢[PRAAx] fillingValid D d)
    (u : Γ ⊢[PRAAx] unitaryInputs D U d)
    (e : Γ ⊢[PRAAx] sameValues D B (composition D A U d) d)
    (h : let b := retainedFillingCount D d
         Γ ⊢[PRAAx] squaredGain (operator D B d) b b q) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (operator D A d) b b q := by
  dsimp only at h
  ipra_rw [operator_equal_code hd e] at h using [subst_squaredGain]
  exact squaredGain_of_rotated_operator hd u h

#print axioms subst_unitaryInputs
#print axioms unitary_at
#print axioms gram_identities
#print axioms operator_identity_code
#print axioms operator_unitary
#print axioms operator_unitary_cells
#print axioms squaredGain_operator_unitary
#print axioms operator_mul_code
#print axioms operator_equal_code
#print axioms squaredGain_rotated_operator
#print axioms squaredGain_of_rotated_operator
#print axioms squaredGain_of_rotation

end LeanProofs.IPRA.Analysis.GaussianFillingAction
