import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRelativeTests
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueValues

/-! # Residue pairing tests for the relative weights of a rational Gram kernel -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalOrthogonalBasis (natCode_inj)
open RationalAlgebra (multiply_congr)
open RationalMetricTraceInequalities (hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations form_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit
  (pair_values compatible subst_compatible credits debits data subst_data)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueGram (matrix)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram (dot subst_dot subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_at {K : PTm 3} {F : PTm 2} {G m D N x y i j : PTm n}
    (h : Γ ⊢[PRAAx] gram K F G m D N x y) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] represents K F G m D x y i j := by
  have row : Γ ⊢[PRAAx] gramRow K F G m D N x y i := by
    ipra_elim h at i with [hi] using [gram,subst_gramRow]
  ipra_elim row at j with [hj] using [gramRow,subst_represents]

theorem gram_symmetric {K : PTm 3} {F : PTm 2} {G m D N x y i j : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst3 K i j y ≐ inst3 K j i y := by
  apply natCode_inj
  refine rationalEq_trans (rationalEq_symm (gram_at h hi hj)) ?_
  refine rationalEq_trans ?_ (gram_at h hj hi)
  exact rationalEq_of_eq (multiply_congr (.eqRefl _)
    (hsInner_symm _ _ _ _ _ _ gs gs (symmetric_positive_nonzero _ _ gs gp)))

def rowCondition (p D X Y : PTm 2) (G N q u r i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ compatible D X Y (Syn.shift N) (Syn.shift q)
    (Syn.shift i) (var 0) (inst2 p (var 0) (pairT (Syn.shift i) (Syn.shift u))) (Syn.shift r))

def conditions (p D X Y : PTm 2) (G N q u r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ rowCondition p D X Y (Syn.shift G)
    (Syn.shift N) (Syn.shift q) (Syn.shift u) (Syn.shift r) (var 0))

ipra_subst rowCondition [Syn.subst_shift,Syn.shift_subst]
ipra_subst conditions [Syn.subst_shift,Syn.shift_subst]

theorem compatible_at {p D X Y : PTm 2} {G N q u r i j : PTm n}
    (h : Γ ⊢[PRAAx] conditions p D X Y G N q u r)
    (hi : Γ ⊢[PRAAx] lt i G) (hj : Γ ⊢[PRAAx] lt j G) :
    Γ ⊢[PRAAx] compatible D X Y N q i j (inst2 p j (pairT i u)) r := by
  have row : Γ ⊢[PRAAx] rowCondition p D X Y G N q u r i := by
    ipra_elim h at i with [hi] using [conditions,subst_rowCondition]
  ipra_elim row at j with [hj] using [rowCondition,subst_compatible,subst_inst2]

def symmetricRow (K : PTm 3) (G y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    inst3 K (Syn.shift i) (var 0) (Syn.shift y) ≐ inst3 K (var 0) (Syn.shift i) (Syn.shift y))

def symmetricEntries (K : PTm 3) (G y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ symmetricRow K (Syn.shift G) (Syn.shift y) (var 0))

ipra_subst symmetricRow [Syn.shift_subst,Syn.subst_shift]
ipra_subst symmetricEntries [Syn.shift_subst,Syn.subst_shift]

theorem symmetric_at {K : PTm 3} {G y i j : PTm n}
    (h : Γ ⊢[PRAAx] symmetricEntries K G y) (hi : Γ ⊢[PRAAx] lt i G) (hj : Γ ⊢[PRAAx] lt j G) :
    Γ ⊢[PRAAx] inst3 K i j y ≐ inst3 K j i y := by
  have row : Γ ⊢[PRAAx] symmetricRow K G y i := by
    ipra_elim h at i with [hi] using [symmetricEntries,subst_symmetricRow]
  ipra_elim row at j with [hj] using [symmetricRow,subst_inst3]

theorem residue_pairing_of_symmetry (R : PTm n) {w p D X Y : PTm 2} {G N q u y r : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] symmetricEntries (relative p w) G (pairT u y))
    (a : Γ ⊢[PRAAx] conditions p D X Y G N q u r) :
    Γ ⊢[PRAAx] tests (matrix D X Y)
      (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex.form p (credits w X Y) (debits w D X Y))
      (relative p w) G (N*q) (pairT u y) (pairT R (pairT q r)) (pairT u (data N q R y r)) := by
  unfold tests testRow
  ipra_enter [hi,hj] with [hq,h,a] using [subst_testEntry,subst_symmetricEntries,subst_conditions,subst_data]
  have e := (relative_at p w _ _ _ _).eqSymm.eqTrans
    ((symmetric_at h hi hj).eqTrans (relative_at _ _ _ _ _ _))
  unfold testEntry
  apply ZT.derive
  rw [form_at,ZT.toZ_mul,ZT.toZ_ofNat,natEq (relative_at p w _ _ _ _),← ZT.toZ_ofNat,← ZT.toZ_mul]
  exact pair_values _ _ _ _ _ _ _ _ _ _ _ _ _ hq e (compatible_at a hi hj) (compatible_at a hj hi)

theorem residue_pairing (R : PTm n) {F w p D X Y : PTm 2} {H m d G N q x u y r : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric H m) (gp : Γ ⊢[PRAAx] positivePivots H m)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] gram (relative p w) F H m d G x (pairT u y))
    (a : Γ ⊢[PRAAx] conditions p D X Y G N q u r) :
    Γ ⊢[PRAAx] tests (matrix D X Y)
      (LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex.form p (credits w X Y) (debits w D X Y))
      (relative p w) G (N*q) (pairT u y) (pairT R (pairT q r)) (pairT u (data N q R y r)) := by
  refine residue_pairing_of_symmetry R hq ?_ a
  unfold symmetricEntries symmetricRow
  ipra_enter [hi,hj] with [gs,gp,h] using [subst_symmetric,subst_positivePivots,subst_gram]
  exact gram_symmetric gs gp h hi hj

theorem residue_positive (R : PTm n) {F w p inv D X Y : PTm 2} {H m d G N q x u y r : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric H m) (gp : Γ ⊢[PRAAx] positivePivots H m)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q)
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (h : Γ ⊢[PRAAx] gram (relative p w) F H m d G x (pairT u y))
    (a : Γ ⊢[PRAAx] conditions p D X Y G N q u r) :
    let z := data N q R y r
    let b := ap2 (sumF (debits w D X Y)) G z
    Γ ⊢[PRAAx] le (b+b) (ap2 (sumF (credits w X Y)) G z) :=
  relative_tests gs gp hG perm h (residue_pairing R gs gp hq h a)

#print axioms residue_positive

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
