import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionIteration

/-! # Simultaneous congruences with a common positive modulus

The recursor preserves a split integral inclusion for each initial
segment of tests. The quotient tracks exact divisibility throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalIntegralBlocks (integerRect integer_mul subst_integerRect)
open RationalKernelProduct (levelRestriction)
open RationalLevelPrefix (rows nextRow integer_next)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M W p q k : PTm n}

def valid (M W p k s : PTm n) :=
  restriction M W p k (change s) (quotients s) (retraction s)

def invariant (M W p k : PTm n) := valid M W p k (state W p M k)

ipra_subst valid [subst_restriction,subst_change,subst_quotients,subst_retraction]
ipra_subst invariant [subst_valid,subst_state]

private theorem valid_triple {S R U : PTm n}
    (h : Γ ⊢[PRAAx] restriction M W p k S R U) :
    Γ ⊢[PRAAx] valid M W p k (triple S R U) := by
  have e := snd_pair (Γ := Γ) S (pairT R U)
  unfold valid change quotients retraction triple
  ipra_rw [fst_pair S (pairT R U),e.fstE,e.sndE] using [subst_restriction]
  exact h

theorem base (M W p : PTm n) : Γ ⊢[PRAAx] invariant M W p zero := by
  unfold invariant
  ipra_rw [at_zero] using [subst_valid]
  exact valid_triple (empty (rows W zero p) p M)

private theorem next_valid {s : PTm n} (iw : Γ ⊢[PRAAx] integerRect W q p)
    (hm : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] lt k q)
    (ih : Γ ⊢[PRAAx] valid M W p k s) :
    Γ ⊢[PRAAx] valid M W p (k+one) (update W p M k s) := by
  have is : Γ ⊢[PRAAx] integerRect (change s) p p := ih.andE₁.andE₂.andE₁
  have h := RationalSingleRestriction.solve (integer_mul (integer_next iw hk) is) hm
  exact valid_triple (append iw hk ih h.andE₁ h.andE₂)

private theorem advance (iw : Γ ⊢[PRAAx] integerRect W q p)
    (hm : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] lt k q)
    (ih : Γ ⊢[PRAAx] invariant M W p k) :
    Γ ⊢[PRAAx] invariant M W p (succ k) := by
  unfold invariant
  ipra_rw [at_succ] using [subst_valid]
  have e : Γ ⊢[PRAAx] succ k ≐ k+one := by ipra_ring
  ipra_rw [e] using [subst_valid]
  exact next_valid iw hm hk ih

theorem finish (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] invariant M W p q := by
  ipra_binduct_upto q using [subst_invariant]
  · exact base _ _ _
  · ipra_step [ih,hlt] with [iw,hm] using [subst_integerRect]
    exact advance iw hm hlt ih

theorem full {S R U : PTm n} (iw : Γ ⊢[PRAAx] integerRect W q p)
    (h : Γ ⊢[PRAAx] restriction M W p q S R U) :
    Γ ⊢[PRAAx] levelRestriction M S p q W R U q ⋏ integerRect R q p := by
  unfold restriction levelRestriction at h
  ipra_rcases h as ⟨⟨hq,is,_,iu,eq,inv⟩,ir⟩
  have e := matEq_symm (RationalLevelPrefix.full (Γ := Γ) W q p)
  exact .andI (.andI hq (.andI is (.andI iw (.andI iu
    (.andI (matEq_trans (matMul_congr_left S q p p e) eq) inv))))) ir

theorem solve (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M) :
    let s := state W p M q
    Γ ⊢[PRAAx] levelRestriction M (change s) p q W (quotients s) (retraction s) q ⋏
      integerRect (quotients s) q p :=
  full iw (finish iw hm)

#print axioms solve

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
