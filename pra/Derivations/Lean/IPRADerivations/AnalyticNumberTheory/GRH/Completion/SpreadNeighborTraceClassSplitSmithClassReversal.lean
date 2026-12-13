import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassActionCount

/-! Reversing both maps is an involution on the isometry lists.
Consequently isometric objects have the same automorphism order,
also when they arise at different primes. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadResidueInjection (count_lower)
open SpreadMatrixTrace (chain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l i : PTm n}

def reverseIndex (s e p k q l i : PTm n) :=
  isoIndex s e q l p k (backward s e p k q l i) (forward s e p k q l i)

ipra_subst reverseIndex [subst_isoIndex,subst_backward,subst_forward]

def reverseArgs (s e p k q l : PTm n) :=
  pairT (pairT s e) (pairT (pairT p k) (pairT q l))

ipra_subst reverseArgs

def reverseF : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  reverseIndex (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

def reverseG : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  reverseIndex (fstT a) (sndT a) (fstT c) (sndT c) (fstT b) (sndT b) (var 0)

theorem reverseF_at (s e p k q l i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseF i (reverseArgs s e p k q l) ≐ reverseIndex s e p k q l i := by
  ipra_eval [reverseF,reverseArgs,subst_reverseIndex]

theorem reverseG_at (s e p k q l i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseG i (reverseArgs s e p k q l) ≐ reverseIndex s e q l p k i := by
  ipra_eval [reverseG,reverseArgs,subst_reverseIndex]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem reverse_cancel (g : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    let j := reverseIndex s e p k q l i
    Γ ⊢[PRAAx] lt j (isoCount s e q l p k) ⋏ reverseIndex s e q l p k j ≐ i := by
  have a := iso_complete s e hq hl hp hk (iso_flip s e (iso_sound s e hp hk hq hl g))
  have b := iso_complete s e hp hk hq hl (iso_flip s e (iso_sound s e hq hl hp hk a.andE₁))
  exact .andI a.andE₁ (iso_unique s e hp hk hq hl b.andE₁ g (chain b.andE₂.andE₁ a.andE₂.andE₂))

theorem reverse_le :
    Γ ⊢[PRAAx] le (isoCount s e p k q l) (isoCount s e q l p k) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower reverseF reverseG one _ _ (reverseArgs s e p k q l) zero one ?_)
  ipra_enter [hi] with [hp,hk,hq,hl] using [subst_prime,subst_halfRank,subst_isoCount,subst_reverseArgs]
  have r := reverse_cancel _ _ hp hk hq hl hi
  refine .andI (lt_congr (reverseF_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) r.andE₁)
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 reverseG (reverseF_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((reverseG_at _ _ _ _ _ _ _).eqTrans r.andE₂)

theorem isoCount_symm :
    Γ ⊢[PRAAx] isoCount s e p k q l ≐ isoCount s e q l p k :=
  le_antisymm (reverse_le s e hp hk hq hl) (reverse_le s e hq hl hp hk)

theorem same_order (h : Γ ⊢[PRAAx] related s e p k q l) :
    Γ ⊢[PRAAx] isoCount s e p k p k ≐ isoCount s e q l q l :=
  (isoCount_left s e hp hk hq hl hp hk h).eqSymm.eqTrans
    ((isoCount_symm s e hq hl hp hk).eqTrans (isoCount_left s e hq hl hp hk hq hl
      (related_symm s e hp hk hq hl h)))

#print axioms reverseF_at
#print axioms reverseG_at
#print axioms reverse_cancel
#print axioms reverse_le
#print axioms isoCount_symm
#print axioms same_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
