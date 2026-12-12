import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLocalBasis

/-! The reference index is determined by the two endpoint
words. When these agree, the relative matrix at just the
place being counted recovers the local index. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem same_ref (V : PTm 2) (U : PTm 3) (p N z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] equalMod (rows U) p N (pairT i z) (pairT j z)) :
    Γ ⊢[PRAAx] refIndex V U p N z i ≐ refIndex V U p N z j :=
  congrInst2 _ (SpreadKrylov.word_congr _ _ _ _ _ hp e) (.eqRefl _)

theorem turn_injective (V : PTm 2) (U : PTm 3) (p r k s d l v i j : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i (lengthAt (pairT l (query p r k s d))))
    (hj : Γ ⊢[PRAAx] lt j (lengthAt (pairT l (query p r k s d)))) :
    let z := key p r k s d l v
    let N := dimension r k
    (Γ ⊢[PRAAx] lt (refIndex V U p N z i) (lengthAt (pairT l (query p r k s d)))) →
    (Γ ⊢[PRAAx] equalMod (rows U) p N (pairT i z) (pairT j z)) →
    (Γ ⊢[PRAAx] slice p N l (turn V U p N s z i) ≐ slice p N l (turn V U p N s z j)) →
    (Γ ⊢[PRAAx] i ≐ j) := by
  intro z N hb rowsEq same
  have ai := basis_valid p r k s d l v i f hi
  have aj := basis_valid p r k s d l v j f hj
  have ref := basis_valid p r k s d l v _ f hb
  have e := same_ref V U _ _ _ _ _ f.andE₁ rowsEq
  unfold turn at same
  ipra_rw [← e] at same using [subst_slice,subst_relative,subst_basis]
  exact slice_injective _ _ _ _ _ _ _ _ _ hi hj (recover_slice _ _ _ _ _ _ _ f hl ai aj ref same)

#print axioms same_ref
#print axioms turn_injective

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
