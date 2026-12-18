import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainLevel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLocalCancel

/-! Use the first vector word as the common orbit parameter.
Each projected index returns a group word with that local rank.
This also applies to the two computed reference indices. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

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

def key (p r k s d l v : PTm n) :=
  SpreadKrylov.args p (dimension r k) (r+r) (pairT v (pairT l (query p r k s d)))

def basis (p N s z i : PTm n) := groupWord p N s (inst2 owner i z)

def refIndex (V : PTm 2) (U : PTm 3) (p N z i : PTm n) :=
  inst2 (pairRef V U) (word (rows U) p N (pairT i z)) z

def turn (V : PTm 2) (U : PTm 3) (p N s z i : PTm n) :=
  relative p N s (basis p N s z i) (basis p N s z (refIndex V U p N z i))

ipra_subst key [SpreadKrylov.subst_args]
ipra_subst basis
ipra_subst refIndex
ipra_subst turn

theorem basis_valid (p r k s d l v i : PTm n) (f : Γ ⊢[PRAAx] field p (dimension r k))
    (hi : Γ ⊢[PRAAx] lt i (lengthAt (pairT l (query p r k s d)))) :
    Γ ⊢[PRAAx] belongs p (dimension r k) s (basis p (dimension r k) s (key p r k s d l v) i) :=
  word_belongs _ _ _ _ f (owner_valid _ _ _ _ _ _ _ _ hi).andE₁

theorem basis_rank (p r k s d l v i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (lengthAt (pairT l (query p r k s d)))) :
    let w := query p r k s d
    let a := basis p (dimension r k) s (key p r k s d l v) i
    Γ ⊢[PRAAx] size (LocalImages.imageBit keep) (slice p (dimension r k) l a) (pairT l w) ≐ i := by
  intro w a
  let N := dimension r k
  let u := blockPayload p r k s (chainForm p r k s)
  let g := inst2 owner i (key p r k s d l v)
  have e : Γ ⊢[PRAAx] LocalImages.projection w l g ≐ slice p N l a := by
    unfold LocalImages.projection slice
    have width : Γ ⊢[PRAAx] LocalImages.width w ≐ base p N :=
      LocalImages.source_width p N s (support p r k s) d u
    have atG : Γ ⊢[PRAAx] LocalImages.groupAt w g ≐ a :=
      LocalImages.source_word p N s (support p r k s) d u g
    ipra_rw [width,atG] using [Foundations.RuntimePermutationWords.subst_digit]
  ipra_rw [← e] using [subst_size]
  exact (owner_valid p r k s d l v i hi).andE₂.andE₂

theorem slice_injective (p r k s d l v i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (lengthAt (pairT l (query p r k s d))))
    (hj : Γ ⊢[PRAAx] lt j (lengthAt (pairT l (query p r k s d)))) :
    let z := key p r k s d l v
    let N := dimension r k
    (Γ ⊢[PRAAx] slice p N l (basis p N s z i) ≐ slice p N l (basis p N s z j)) →
    (Γ ⊢[PRAAx] i ≐ j) := by
  intro z N e
  have a := basis_rank p r k s d l v i hi
  have b := basis_rank p r k s d l v j hj
  exact a.eqSymm.eqTrans ((congrAp2 (sumF (Foundations.BoundedReflection.sgB
    (LocalImages.imageBit keep))) e (.eqRefl _)).eqTrans b)

#print axioms basis_valid
#print axioms basis_rank
#print axioms slice_injective

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
