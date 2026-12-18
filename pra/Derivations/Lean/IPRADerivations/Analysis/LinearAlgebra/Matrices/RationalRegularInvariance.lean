import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentral
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalOrbitPairing
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation

/-! # Full conjugation averages for central coefficients

Cyclic invariance gives equality of the rational values under
conjugation. Canonical entries then give equality of the codes,
as required by the permutation mean. Rows of complementary
projectors are canonical by construction. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (wellFormedRect_matAdd)
open RationalDivision (rationalEq_of_eq rationalEq_trans recode_eq_of_rationalEq)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra (wellFormedRect wellFormedRect_at subst_wellFormedRect)
open RationalMatrixFamilies (rowBody)
open RationalNormalForm (wellFormed subst_wellFormed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N M k i w : PTm n} {c : PTm 2}

namespace RationalSignedPairing

def canonicalValues (c : PTm 2) (N w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ wellFormed (inst2 c (var 0) (Syn.shift w)))

ipra_subst canonicalValues [Syn.shift_subst,Syn.subst_shift,subst_wellFormed,subst_inst2]

theorem canonical_at (h : Γ ⊢[PRAAx] canonicalValues c N w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] wellFormed (inst2 c i w) := by
  ipra_elim h at i with [hi] using [canonicalValues,subst_wellFormed,subst_inst2]

theorem canonical_row (h : Γ ⊢[PRAAx] wellFormedRect M k N) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] canonicalValues rowBody N (pairT M i) := by
  unfold canonicalValues
  ipra_enter [hj] with [h,hi] using [subst_wellFormedRect,subst_wellFormed,subst_inst2]
  ipra_rw [RationalMatrixFamilies.row_at _ _ _] using [subst_wellFormed]
  exact wellFormedRect_at h hi hj

theorem canonical_complement (M : PTm n) (pos : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] canonicalValues rowBody N (pairT (complement M N) zero) :=
  canonical_row (wellFormedRect_matAdd _ _ N N) pos

end RationalSignedPairing

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks permutation_mixed
    conjugation undoConjugation conjugation_at permutes_conjugation)
open RationalPermutationSum (reindexes subst_reindexes subst_permutes)
open RationalSignedPairing (canonicalValues canonical_at subst_canonicalValues invariant)

variable {q p d f g : PTm n}

theorem central_conjugate (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] rationalEq (inst2 c (inst2 conjugation i (pairT g (args q p d f))) w)
      (inst2 c i w) := by
  have perm := permutes_ranks hq hp hg
  have back := inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₂ hi
  have e := (conjugation_at hq hp hg hi).eqTrans (permutation_mixed hq hp hg hi hg)
  refine rationalEq_trans (rationalEq_of_eq (congrInst2 _ e (.eqRefl _))) ?_
  exact rationalEq_trans (central_at hc (range_at _ _ _ _ perm.andE₂.andE₁ hi) hg)
    (rationalEq_of_eq (congrInst2 _ back (.eqRefl _)))

theorem central_reindexes (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (can : Γ ⊢[PRAAx] canonicalValues c (total q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] reindexes c c conjugation (total q p d f) w w (pairT g (args q p d f)) := by
  unfold reindexes
  ipra_enter [hi] with [hq,hp,hc,can,hg] using [subst_total,subst_args,subst_central,
    subst_canonicalValues,subst_inst2]
  have hj := range_at _ _ _ _ (permutes_conjugation hq hp hg).andE₁ hi
  exact (normalize_fixed_point _ (canonical_at can hj)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq (central_conjugate hq hp hc hg hi)).eqTrans
      (normalize_fixed_point _ (canonical_at can hi)))

theorem central_invariant (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (can : Γ ⊢[PRAAx] canonicalValues c (total q p d f) w) :
    let N := total q p d f
    Γ ⊢[PRAAx] invariant conjugation undoConjugation c N N w (args q p d f) := by
  unfold invariant
  ipra_enter [hg] with [hq,hp,hc,can] using [subst_total,subst_args,subst_central,
    subst_canonicalValues,subst_permutes,subst_reindexes]
  exact .andI (permutes_conjugation hq hp hg) (central_reindexes hq hp hc can hg)

#print axioms RationalSignedPairing.canonical_complement
#print axioms central_invariant

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
