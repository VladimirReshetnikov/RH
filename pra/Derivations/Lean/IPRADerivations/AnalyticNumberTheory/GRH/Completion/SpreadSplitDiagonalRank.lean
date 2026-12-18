import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPhaseLevel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitDiagonalUnit

/-! Read the scalar index from the actual character data.
The lookup uses the chain dimensions already present in the
support key and needs no auxiliary list of group elements. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

def key (p r k s d : PTm n) :=
  pairT d (input p (dimension r k) s (normalizedInput p r k s))

def scan (p N s a u : PTm n) :=
  let dims := sndT (sndT (sndT (sndT (sndT u))))
  groupRank p N s (diagonal p N s (fstT dims) (sndT dims) a)

def selector : PTm 2 :=
  let w := sndT (sndT (var 1))
  let x := fstT w
  scan (fstT (fstT x)) (sndT (fstT x)) (sndT x) (succ (var 0)) (sndT w)

ipra_subst key
ipra_subst scan

theorem scan_at (p N s a r k t b c e f : PTm n) :
    Γ ⊢[PRAAx] scan p N s a (pairT t (pairT b (pairT c (pairT e (pairT f (pairT r k)))))) ≐
      groupRank p N s (diagonal p N s r k a) := by
  dsimp only [scan]
  ipra_pair_simp using [subst_groupRank,subst_diagonal]

theorem select_at (p N s d u x j : PTm n) :
    Γ ⊢[PRAAx] inst2 selector j (pairT x (pairT d (input p N s u))) ≐ scan p N s (succ j) u := by
  unfold input parameters
  ipra_eval [selector,subst_scan]

theorem scalar_unit (p j : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hj : Γ ⊢[PRAAx] lt j (pred p)) : Γ ⊢[PRAAx] isUnit p (succ j) := by
  have ha : Γ ⊢[PRAAx] lt (succ j) p := by ipra_le! with [hj,Common.pos_of_two_le pr.andE₁]
  ipra_cases (SpreadClassMass.residue_cases pr ha) as [z,h]
  · exact succ_ne_zero' _ z
  · exact h

theorem select_rank (p r k s d x j : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    let N := dimension r k
    let g := inst2 selector j (pairT x (key p r k s d))
    Γ ⊢[PRAAx] lt g (survivors p N s) ⋏
      groupWord p N s g ≐ diagonal p N s r k (succ j) := by
  intro N g
  have f : Γ ⊢[PRAAx] field p N := .andI pr.andE₁ (.andI (by ipra_le! using [N,dimension]) pr)
  have e : Γ ⊢[PRAAx] g ≐ groupRank p N s (diagonal p N s r k (succ j)) := by
    refine (select_at p N s d (normalizedInput p r k s) x j).eqTrans ?_
    unfold normalizedInput blockPayload payload radixData blockParams shapeData
    exact scan_at _ _ _ _ _ _ _ _ _ _ _
  ipra_rw [e] using [subst_groupWord]
  exact word_rank _ _ _ _ f (diag_belongs _ _ _ _ _ _ f (scalar_unit p j pr hj))

theorem selected (p r k s d x : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] SpreadClassMass.selection selector (pred p) (survivors p (dimension r k) s)
      x (key p r k s d) := by
  unfold SpreadClassMass.selection
  ipra_enter [hj] with [pr] using [Fermat.subst_prime,subst_key,subst_survivors,subst_dimension]
  exact (select_rank _ _ _ _ _ _ _ pr hj).andE₁

#print axioms select_rank
#print axioms selected

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
