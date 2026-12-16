import IPRADerivations.Combinatorics.WeightedTests.SpreadPortionErrors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCross
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitComparison

/-! # Collect the eligible squares and the remaining pairings

Each matrix Bᵢ is split into K pieces. Piece zero can contain
all ineligible terms. The pairing bounds may have either sign,
but we use a nonnegative total error allowance at each i. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalClearedSums (clear_comparison)
open RationalFiniteSum (sum subst_sum)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalEq subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalAlgebra (multiply_add)
open LeanProofs.IPRA.Combinatorics.WeightedTests (comparison portion portion_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pieces (X R : PTm 2) (H s B K x w Q E c e : PTm n) :=
  matEq B (matSum X K x s) s s ⋏ crossBounds X R H H B s K x w ⋏
  rationalEq (multiply (natCode Q) (eligibleMass X H H s K x)) (natCode c) ⋏
  rationalEq (multiply (natCode E) (sum R K w)) (natCode e)

ipra_subst pieces [subst_matEq,subst_matSum,subst_rationalEq,subst_multiply,subst_natCode,subst_sum]

def decomposition (B X R Y Z : PTm 2) (H s N K r x w Q E y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ pieces X R (Syn.shift H) (Syn.shift s)
    (inst2 B (var 0) (Syn.shift r)) (Syn.shift K) (pairT (var 0) (Syn.shift x))
    (pairT (var 0) (Syn.shift w)) (Syn.shift Q) (Syn.shift E)
    (inst2 Y (var 0) (Syn.shift y)) (inst2 Z (var 0) (Syn.shift z)))

ipra_subst decomposition [Syn.shift_subst,Syn.subst_shift]

theorem piece_comparison {B X R Y Z : PTm 2} {H s N K r x w Q E y z : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] decomposition B X R Y Z H s N K r x w Q E y z) :
    Γ ⊢[PRAAx] comparison squares Y Z N (squareData B H s N r) y z
      (scaleOf B H s N r) Q E one one one := by
  unfold comparison
  ipra_enter [hi] with [hs,hp] using [subst_symmetric,subst_positivePivots,
    subst_inst2,subst_squareData,subst_scaleOf]
  have row := h.allOpen.wk.impE hi
  unfold pieces at row
  ipra_rcases row as ⟨split,cross,diag,err⟩
  refine clear_comparison (square_at B _ hs hp hi) diag err ?_
  exact rationalLE_congr (.eqRefl _) (multiply_add _ _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative one) (cross_bound split cross))

theorem piece_portions {B X R Y Z f h : PTm 2} {H s N K r x w Q E y z v u I T : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pos : Γ ⊢[PRAAx] le one E)
    (split : Γ ⊢[PRAAx] decomposition B X R Y Z H s N K r x w Q E y z)
    (err : Γ ⊢[PRAAx] le (T*portion Z f h N z v u) (E*I)) :
    Γ ⊢[PRAAx] le (T*(Q*portion squares f h N (squareData B H s N r) v u))
      (T*(scaleOf B H s N r*portion Y f h N y v u)+Q*(scaleOf B H s N r*I)) :=
  portion_error pos (piece_comparison hs hp split) err

#print axioms piece_portions

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
