import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRetainedGramEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedRowError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalZeroPairing

/-! # Entrywise translation discrepancies on a fiber

The error family is indexed before translation. Only the fiber
supporting the coefficients needs bounds, since all other rows
are set to zero before applying projection contractivity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative natCode_multiply
  natCode_order)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalBlockTriangular (zeroMat)
open RationalEnergyComparison (cancel_scale)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowCaps hs_zero_left kept kept_hit kept_miss arguments subst_arguments)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalNaturalProducts (multiply_interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E tag : PTm 2}
  {N V s i t u e z D A Z b : PTm n}

theorem norm_of_total
    (m : Γ ⊢[PRAAx] matEq Z (realified A s s) (s*two) (s*two))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total A s s)) (natCode b)) :
    let k := s*two
    let I := identityMat k
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq I I Z k k)) (natCode (b*two)) := by
  intro k I
  have eq := norm_eq_total (matEq_refl I k k) m (coordinates A s s)
  exact rationalLE_congr ((multiply_interchange _ _ _).eqTrans (multiply_congr (.eqRefl _) eq.eqSymm))
    ((multiply_commutative _ _).eqTrans (natCode_multiply _ _))
    (multiply_monotone _ _ _ (natCode_nonnegative two) bound)

theorem total_of_norm
    (m : Γ ⊢[PRAAx] matEq Z (realified A s s) (s*two) (s*two))
    (bound : let k := s*two
      let I := identityMat k
      Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq I I Z k k)) (natCode (b*two))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (total A s s)) (natCode b) := by
  have eq := norm_eq_total (matEq_refl (identityMat (s*two)) _ _) m (coordinates A s s)
  exact cancel_scale Common.one_le_two (rationalLE_congr
    ((multiply_congr (.eqRefl _) eq).eqTrans (multiply_interchange _ _ _))
    ((natCode_multiply b two).eqSymm.eqTrans (multiply_commutative _ _)) bound)

def translationData (V s i e u : PTm n) := pairT (pairT V s) (pairT e (pairT i u))

ipra_subst translationData []

def discrepancies (E : PTm 2) : PTm 2 :=
  let vs := fstT (var 1)
  let et := sndT (var 1)
  let j := inst2 (permutation false) (var 0) (sndT et)
  residual (fstT vs) (inst2 E (var 0) (fstT et)) (inst2 E j (fstT et)) (sndT vs)

theorem discrepancies_at (E : PTm 2) (V s i e u t : PTm n) :
    let j := inst2 (permutation false) t (pairT i u)
    Γ ⊢[PRAAx] inst2 (discrepancies E) t (translationData V s i e u) ≐
      residual V (inst2 E t e) (inst2 E j e) s := by
  change Γ ⊢[PRAAx] Syn.subst ![t,translationData V s i e u] (discrepancies E) ≐ _
  simp only [discrepancies,subst_residual,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [translationData,subst_residual,subst_inst2]

def translationEntries (E tag : PTm 2) (V s N i e u z D : PTm n) :=
  let j := inst2 (permutation false) (var 0) (pairT (Syn.shift i) (Syn.shift u))
  let X := residual (Syn.shift V) (inst2 E (var 0) (Syn.shift e)) (inst2 E j (Syn.shift e)) (Syn.shift s)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 tag (var 0) (Syn.shift z) ≐ zero) ⟶
    radius X (Syn.shift s) (Syn.shift s) one (succ (Syn.shift N*Syn.shift D*Syn.shift s)))

ipra_subst translationEntries [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_residual,subst_radius]

theorem translationEntries_at (h : Γ ⊢[PRAAx] translationEntries E tag V s N i e u z D)
    (ht : Γ ⊢[PRAAx] lt t N) (hit : Γ ⊢[PRAAx] inst2 tag t z ≐ zero) :
    let j := inst2 (permutation false) t (pairT i u)
    Γ ⊢[PRAAx] radius (residual V (inst2 E t e) (inst2 E j e) s) s s one (succ (N*D*s)) := by
  ipra_elim h at t with [ht,hit] using [translationEntries,subst_inst2,subst_radius,subst_residual]

def restrictedDiscrepancies (E tag : PTm 2) := kept tag (realifiedRows (discrepancies E))

def restrictedData (V s i e u z : PTm n) :=
  arguments zero (s*two) z (pairT s (translationData V s i e u))

ipra_subst restrictedData [subst_arguments,subst_translationData]

theorem restricted_hit (E : PTm 2) (V s i e u : PTm n) (hit : Γ ⊢[PRAAx] inst2 tag t z ≐ zero) :
    let j := inst2 (permutation false) t (pairT i u)
    Γ ⊢[PRAAx] inst2 (restrictedDiscrepancies E tag) t (restrictedData V s i e u z) ≐
      realified (residual V (inst2 E t e) (inst2 E j e) s) s s := by
  refine (kept_hit _ _ _ hit).eqTrans ((realifiedRows_at _ _ _ _).eqTrans ?_)
  ipra_rw [discrepancies_at] using [subst_realified]

private theorem zero_norm (D k : PTm n) :
    let I := identityMat k
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq I I (zeroMat k k) k k)) (natCode k) := by
  exact rationalLE_congr ((multiply_congr (.eqRefl _) (hs_zero_left _ _ _ _)).eqTrans
    (natCode_multiply _ _)).eqSymm (.eqRefl _) (natCode_order _ _ (le_congr
      (mul_zero D).eqSymm (.eqRefl _) (zero_le k)))

theorem restricted_caps (h : Γ ⊢[PRAAx] translationEntries E tag V s N i e u z D) :
    let k := s*two
    let I := identityMat k
    Γ ⊢[PRAAx] rowCaps (restrictedDiscrepancies E tag) I I k N
      (restrictedData V s i e u z) (N*D) k := by
  dsimp only [rowCaps]
  ipra_enter [ht] with [h] using [subst_translationEntries,subst_rationalLE,subst_multiply,
    subst_natCode,subst_hsNormSq,subst_identityMat,subst_inst2,subst_restrictedData]
  ipra_scope t sh _
  ipra_rcases eq_or_ne (inst2 tag t (sh z)) zero as hit | miss with [ht,h]
  · exact norm_of_total (matEq_of_eq (restricted_hit E _ _ _ _ _ hit))
      (total_of_small_entries (translationEntries_at h ht hit))
  unfold restrictedDiscrepancies restrictedData
  ipra_rw [kept_miss _ _ _ miss] using [subst_rationalLE,subst_multiply,subst_hsNormSq]
  exact zero_norm _ _

#print axioms total_of_norm
#print axioms restricted_caps

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
