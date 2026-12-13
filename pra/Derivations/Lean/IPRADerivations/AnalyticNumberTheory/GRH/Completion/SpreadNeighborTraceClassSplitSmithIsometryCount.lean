import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithIsometryList

/-! Completeness and uniqueness for the list with inverse witnesses.
The index is computed from the positions of the two maps. Equality of
forward maps alone forces equality of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadMatrixTrace (same chain flip subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank eqK equalizer_unique equalizer_factor)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd pair_eta)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l i j X Y : PTm n}

def address (s e p k q l X Y : PTm n) :=
  mapIndex s e p k q l X * mapCount s e q l p k + mapIndex s e q l p k Y

def isoIndex (s e p k q l X Y : PTm n) :=
  rank (eqK inverseTest both) (address s e p k q l X Y) (inverseArgs s e p k q l)

theorem index_congr (s e p k q l : PTm n) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] mapAt s e p k q l i ≐ mapAt s e p k q l j := by
  have g (c W y : PTm n) : Γ ⊢[PRAAx] rawMap c W y i ≐ rawMap c W y j := by
    ipra_rw [h] using [subst_rawMap]
  exact (raw_map s e p k q l i).eqSymm.eqTrans
    ((g (p*q) (halfRank s e) (arguments s e p k q l)).eqTrans (raw_map s e p k q l j))

private theorem move_bits {a b c d N : PTm n}
    (x : Γ ⊢[PRAAx] a ≐ b) (y : Γ ⊢[PRAAx] c ≐ d)
    (t : Γ ⊢[PRAAx] inversePair b d N) : Γ ⊢[PRAAx] inverseBits a c N ≐ pairT one one := by
  ipra_rw [x,y] using [subst_inverseBits]
  exact bits_of_inverse t

private theorem move_same {a b c N : PTm n}
    (x : Γ ⊢[PRAAx] a ≐ b) (t : Γ ⊢[PRAAx] same b c N N) : Γ ⊢[PRAAx] same a c N N := by
  ipra_rw [x] using [subst_same]
  exact t

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem iso_complete (h : Γ ⊢[PRAAx] isometry s e p k q l X Y) :
    let r := isoIndex s e p k q l X Y
    let N := width s e
    Γ ⊢[PRAAx] lt r (isoCount s e p k q l) ⋏
      same (forward s e p k q l r) X N N ⋏ same (backward s e p k q l r) Y N N := by
  intro r N
  let w := address s e p k q l X Y
  let m := mapCount s e q l p k
  let a := mapIndex s e p k q l X
  let b := mapIndex s e q l p k Y
  have u := map_complete s e hp hk hq hl h.andE₁
  have v := map_complete s e hq hl hp hk h.andE₂.andE₁
  have z := Common.pos_of_one_le (le_trans (Common.one_le_succ _) v.andE₁)
  have d : Γ ⊢[PRAAx] quo w m ≐ a := pair_fst z v.andE₁
  have f : Γ ⊢[PRAAx] rem w m ≐ b := pair_snd z v.andE₁
  have t := inverse_transport u.andE₂ v.andE₂ h.andE₂.andE₂
  have y : Γ ⊢[PRAAx] inst2 inverseTest w (inverseArgs s e p k q l) ≐
      inst2 both w (inverseArgs s e p k q l) := by
    refine (inverse_test s e p k q l w).eqTrans (Prf.eqTrans ?_ (both_at _ _).eqSymm)
    exact move_bits (index_congr s e p k q l d) (index_congr s e q l p k f) t
  have a' := equalizer_factor inverseTest both (pair_lt u.andE₁ v.andE₁) y
  have l' := index_congr s e p k q l ((congrAp2 quoF a'.andE₂ (.eqRefl m)).eqTrans d)
  have r' := index_congr s e q l p k ((congrAp2 remF a'.andE₂ (.eqRefl m)).eqTrans f)
  exact .andI a'.andE₁ (.andI (move_same l' u.andE₂) (move_same r' v.andE₂))

theorem iso_unique (h : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (g : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (e' : Γ ⊢[PRAAx] same (forward s e p k q l i) (forward s e p k q l j)
      (width s e) (width s e)) : Γ ⊢[PRAAx] i ≐ j := by
  have a := coordinates s e h
  have b := coordinates s e g
  have x := (iso_sound s e hp hk hq hl h).andE₂
  have y := (iso_sound s e hp hk hq hl g).andE₂
  have t := inverse_unique x.andE₁.andE₁ y.andE₁.andE₁ x.andE₂ y.andE₂ e'
  have u := map_unique s e hp hk hq hl a.andE₁ b.andE₁ e'
  have v := map_unique s e hq hl hp hk a.andE₂ b.andE₂ t
  have z := Common.pos_of_one_le (le_trans (Common.one_le_succ _) a.andE₂)
  have w := (pair_eta z (isoWord s e p k q l i)).eqTrans
    ((congrAdd (congrMul u (.eqRefl _)) v).eqTrans (pair_eta z _).eqSymm)
  exact (equalizer_unique inverseTest both h w).eqTrans
    (equalizer_unique inverseTest both g (.eqRefl _)).eqSymm

#print axioms index_congr
#print axioms iso_complete
#print axioms iso_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
