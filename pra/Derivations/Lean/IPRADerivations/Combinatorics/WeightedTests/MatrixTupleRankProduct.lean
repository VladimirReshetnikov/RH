import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCartesian
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankAssociativity

/-! # Inverse translation on the ranks at one modulus

Project the simultaneous composition law onto the first factor.
Surjectivity of this projection follows by pairing each rank with zero. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f g h t : PTm n}

open Simultaneous (leftRank leftRank_permutation permutation_range) in
private theorem left_compose (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total p p d f))
    (hh : Γ ⊢[PRAAx] lt h (Simultaneous.total p p d f))
    (ht : Γ ⊢[PRAAx] lt t (Simultaneous.total p p d f)) :
    let L := leftRank p p d f
    let u := args p d f
    let x := inst2 (permutation false) (L h) (pairT (L g) u)
    let read := fun a i => inst2 (permutation true) i (pairT a u)
    Γ ⊢[PRAAx] read x (L t) ≐ read (L h) (read (L g) (L t)) := by
  have gh := range_at _ _ _ _ (permutation_range false hp hp hg) hh
  have gt := range_at _ _ _ _ (permutation_range true hp hp hg) ht
  have e := (leftRank_permutation true hp hp gh ht).eqSymm
  ipra_rw [Simultaneous.permutation_compose hp hp hg hh ht,
    leftRank_permutation true hp hp hh gt,leftRank_permutation true hp hp hg ht,
    leftRank_permutation false hp hp hg hh] at e using [Simultaneous.subst_leftRank,subst_inst2]
  exact e

theorem permutation_compose (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hh : Γ ⊢[PRAAx] lt h (total p d f))
    (ht : Γ ⊢[PRAAx] lt t (total p d f)) :
    let u := args p d f
    let x := inst2 (permutation false) h (pairT g u)
    let read := fun a i => inst2 (permutation true) i (pairT a u)
    Γ ⊢[PRAAx] read x t ≐ read h (read g t) := by
  have z := total_pos d f hp
  have e := left_compose hp (Simultaneous.pairRank_lt hp hp hg z)
    (Simultaneous.pairRank_lt hp hp hh z) (Simultaneous.pairRank_lt hp hp ht z)
  have eg := (Simultaneous.ranks_pair hp hp hg z).andE₁
  have eh := (Simultaneous.ranks_pair hp hp hh z).andE₁
  have et := (Simultaneous.ranks_pair hp hp ht z).andE₁
  have em := congrInst2 (permutation false) eh (Common.congrPairT eg (.eqRefl (args p d f)))
  have er := congrInst2 (permutation true) et (Common.congrPairT eg (.eqRefl (args p d f)))
  exact (congrInst2 _ et.eqSymm (Common.congrPairT em.eqSymm (.eqRefl _))).eqTrans
    (e.eqTrans (congrInst2 _ er (Common.congrPairT eh (.eqRefl _))))

theorem relative_translate (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hh : Γ ⊢[PRAAx] lt h (total p d f))
    (ht : Γ ⊢[PRAAx] lt t (total p d f)) :
    let u := args p d f
    let mul := fun i => inst2 (permutation false) i (pairT g u)
    let read := fun a i => inst2 (permutation true) i (pairT a u)
    Γ ⊢[PRAAx] read (mul h) (mul t) ≐ read h t := by
  have perm := permutes_ranks hp hg
  exact (permutation_compose hp hg hh (range_at _ _ _ _ perm.andE₁ ht)).eqTrans
    (congrInst2 _ (inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₁ ht) (.eqRefl _))

#print axioms permutation_compose
#print axioms relative_translate

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
