import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberPermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse

/-! # A left inverse suffices on a finite fiber

Extend the two maps by the identity. The forward extension is a
bounded injection, so every live index has a preimage. This also
places the inverse of a fiber element back in the fiber. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalPermutationSum (boundedRange inverseLaw subst_inverseLaw inverse_at)
open FiniteInjectionInverse (injective preimage_spec)
open private distinctRow from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag p q : PTm 2} {N z u i j : PTm n}

theorem injective_of_left (left : Γ ⊢[PRAAx] inverseLaw p q N z) :
    Γ ⊢[PRAAx] injective p N z := by
  unfold injective distinctRow
  ipra_enter [hi,hj,eq] with [left] using [subst_inverseLaw,subst_inst2]
  exact (inverse_at p q _ _ _ left hi).eqSymm.eqTrans
    ((congrInst2 q eq (.eqRefl _)).eqTrans (inverse_at p q _ _ _ left hj))

theorem right_of_left (range : Γ ⊢[PRAAx] boundedRange p N z)
    (left : Γ ⊢[PRAAx] inverseLaw p q N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 q i z) N ⋏ (inst2 p (inst2 q i z) z ≐ i) := by
  have h := preimage_spec p N z i range (injective_of_left left) hi
  have e := (congrInst2 q h.andE₂.eqSymm (.eqRefl _)).eqTrans (inverse_at p q _ _ _ left h.andE₁)
  exact .andI (lt_congr e.eqSymm (.eqRefl _) h.andE₁) ((congrInst2 p e (.eqRefl _)).eqTrans h.andE₂)

theorem inverse_fiber (h : Γ ⊢[PRAAx] fiberLaw tag p q N j z u) :
    Γ ⊢[PRAAx] fiberLaw tag q p N j z u := by
  have both := fiber_laws h
  unfold fiberLaw
  ipra_enter [hi,hit] with [both] using [GaussianRationalPermutationSum.subst_boundedRange,
    subst_inverseLaw,subst_fiberData,subst_inst2]
  have back := right_of_left both.andE₁ both.andE₂ hi
  ipra_rw [onFiber_hit q _ hit] at back using [subst_inst2]
  refine .andI back.andE₁ ?_
  ipra_scope k sh _
  ipra_rcases eq_or_ne (inst2 tag (inst2 q k (sh u)) (sh z)) (sh j) as yes | no with [back,hit]
  · exact .andI yes ((onFiber_hit p _ yes).eqSymm.eqTrans back.andE₂)
  have e := (onFiber_miss p _ no).eqSymm.eqTrans back.andE₂
  exact .botE _ (no.impE ((congrInst2 tag e (.eqRefl _)).eqTrans hit))

theorem permutes_of_forward (h : Γ ⊢[PRAAx] fiberLaw tag p q N j z u) :
    Γ ⊢[PRAAx] permutes (onFiber tag p) (onFiber tag q) N (fiberData j z u) :=
  permutes_fiber h (inverse_fiber h)

#print axioms permutes_of_forward
#print axioms injective_of_left
#print axioms right_of_left
#print axioms inverse_fiber

end LeanProofs.IPRA.Analysis.RationalPermutationSum
