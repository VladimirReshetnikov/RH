import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainReference

/-! The current index witnesses both reference searches.
The resulting indices have the same first-vector key.
The second one also agrees on every entry of the last row. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (firstWord placeKey word rows subst_firstWord subst_placeKey subst_word)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit ex_elim ex_intro)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem same_key (V : PTm 2) (p N L t i j : PTm n)
    (e : Γ ⊢[PRAAx] firstWord V p N t j ≐ firstWord V p N t i) :
    Γ ⊢[PRAAx] placeKey V p N L t i ≐ placeKey V p N L t j := by
  unfold placeKey
  ipra_rw [e] using [SpreadKrylov.subst_args]

theorem vector_spec (V : PTm 2) (p N L t i : PTm n) (hi : Γ ⊢[PRAAx] lt i (lengthAt t)) :
    let z := placeKey V p N L t i
    let a := inst2 (vectorRef V) zero z
    Γ ⊢[PRAAx] lt a (lengthAt t) ⋏ z ≐ placeKey V p N L t a := by
  let v := firstWord V p N t i
  have a := seek_spec _ _ _ _ _ hi (first_label V p N L v t i)
  have ref := vector_ref (Γ := Γ) V p N L v t
  have e := (congrInst2 (firstLabel V) ref (.eqRefl _)).eqTrans a.andE₂
  exact .andI (lt_congr ref.eqSymm (.eqRefl _) a.andE₁) (same_key _ _ _ _ _ _ _
    ((first_label V p N L v t _).eqSymm.eqTrans e))

theorem pair_spec (V : PTm 2) (U : PTm 3) (p N L t i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (lengthAt t)) :
    let z := placeKey V p N L t i
    let b := inst2 (pairRef V U) (word (rows U) p N (pairT i z)) z
    Γ ⊢[PRAAx] lt b (lengthAt t) ⋏ z ≐ placeKey V p N L t b ⋏
      SpreadKrylov.equalMod (rows U) p N (pairT b z) (pairT i z) := by
  let v := firstWord V p N t i
  have a := seek_spec _ _ _ _ _ hi (pair_label V U p N L v t i)
  have ref := pair_ref (Γ := Γ) V U p N L v t (word (rows U) p N (pairT i (placeKey V p N L t i)))
  have e := (pair_label V U p N L v t _).eqSymm.eqTrans
    ((congrInst2 (pairLabel V U) ref (.eqRefl _)).eqTrans a.andE₂)
  have first := (fst_pair _ _).eqSymm.eqTrans ((congrFst e).eqTrans (fst_pair _ _))
  have last := (snd_pair _ _).eqSymm.eqTrans ((congrSnd e).eqTrans (snd_pair _ _))
  exact .andI (lt_congr ref.eqSymm (.eqRefl _) a.andE₁)
    (.andI (same_key _ _ _ _ _ _ _ first) (SpreadKrylov.same_word _ _ _ _ _ hp last))

#print axioms vector_spec
#print axioms pair_spec

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
