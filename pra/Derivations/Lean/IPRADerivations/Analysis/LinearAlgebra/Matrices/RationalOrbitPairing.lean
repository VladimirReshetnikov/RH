import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPeak

/-! # Cleared orbit weights form a scaled Hilbert–Schmidt Gram matrix

The inverse permutation for left multiplication selects the relative
translate. The same common denominator works for every pair of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalMetricTraceInequalities (hsInner hsInner_symm hsInner_congr_matEq)
open RationalIndependentColumns (isometries isometry_at)
open RationalMatrixAverages (test test_body_at)
open RationalGreedySubspaceSelection (translateEnergyBody greedy199Param inst2_translateEnergyBody)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalClearedSums (weights cleared clears_at)
open RationalFiniteSum (denominator)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalOrthogonalBasis (natCode_inj)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem relative_action {U p q : PTm 2} {N m y w i h : PTm n}
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (hi : Γ ⊢[PRAAx] lt i N) (hh : Γ ⊢[PRAAx] lt h N) :
    let j := inst2 q h (pairT i w)
    Γ ⊢[PRAAx] lt j N ⋏ matEq (inst2 U h y)
      (matMul (inst2 U i y) (inst2 U j y) m m m) m m := by
  intro j
  have row := action_at act hi
  have hj := range_at q N _ h row.andE₁.andE₂.andE₁ hh
  have e := inverse_at q p N _ h row.andE₁.andE₂.andE₂.andE₂ hh
  refine .andI hj (matEq_trans (matEq_of_eq (congrInst2 U e.eqSymm (.eqRefl y))) ?_)
  ipra_elim row.andE₂ at j with [hj] using [subst_matEq,subst_matMul,subst_inst2]

theorem translate_inner (U : PTm 2) (A y i h : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let F := translateEnergyBody U
    let z := greedy199Param G H A m s y
    Γ ⊢[PRAAx] hsInner G G (inst2 F i z) (inst2 F h z) m m ≐
      test (inst2 F i z) (inst2 F h z) m := by
  intro F z
  have ev (g : PTm n) : Γ ⊢[PRAAx] matEq (inst2 F g z)
      (energy G H (matMul (inst2 U g y) A m m s) m s) m m :=
    matEq_of_eq (inst2_translateEnergyBody U g G H A m s y)
  refine (hsInner_congr_matEq (ev i) (ev h)).eqTrans ?_
  exact (energy_inner _ _ gs gp hs hp).eqTrans (test_congr (ev i) (ev h)).eqSymm

theorem weight_pairing (A : PTm n) {U p q : PTm 2} {G H N m s y w i h : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (hi : Γ ⊢[PRAAx] lt i N) (hh : Γ ⊢[PRAAx] lt h N) :
    let F := translateEnergyBody U
    let z := greedy199Param G H A m s y
    let D := denominator (orbitTerm U) N (orbitData G H A m s y)
    let j := inst2 q h (pairT i w)
    Γ ⊢[PRAAx] rationalEq (multiply (natCode D) (hsInner G G (inst2 F i z) (inst2 F h z) m m))
      (natCode (inst2 (weights (orbitTerm U)) j (weightData U G H A N m s y))) := by
  intro F z D j
  have rel := relative_action act hi hh
  have row := overlap_row U A gs gp hs hp (isometry_at iso hi) rel.andE₂
  have inner := (translate_inner U A y i h gs gp hs hp).eqTrans row
  have e := inner.eqTrans (test_body_at F (energy G H A m s) m z j).eqSymm
  exact rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) e))
    (clears_at (cleared _ _ _ (orbit_nonnegative U A N y gs gp hs hp)) rel.andE₁)

theorem weight_symmetry (A : PTm n) {U p q : PTm 2} {G H N m s y w i h : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (hi : Γ ⊢[PRAAx] lt i N) (hh : Γ ⊢[PRAAx] lt h N) :
    let W := weights (orbitTerm U)
    let x := weightData U G H A N m s y
    Γ ⊢[PRAAx] inst2 W (inst2 q h (pairT i w)) x ≐ inst2 W (inst2 q i (pairT h w)) x := by
  apply natCode_inj
  refine rationalEq_trans (rationalEq_symm (weight_pairing A gs gp hs hp iso act hi hh)) ?_
  refine rationalEq_trans ?_ (weight_pairing A gs gp hs hp iso act hh hi)
  exact rationalEq_of_eq (multiply_congr (.eqRefl _)
    (hsInner_symm _ _ _ _ _ _ gs gs (symmetric_positive_nonzero _ _ gs gp)))

#print axioms weight_pairing
#print axioms weight_symmetry

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
