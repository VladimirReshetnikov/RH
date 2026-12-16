import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSecondPrefix

/-! # A representative for the first four frame colors

The refined representative has the same first representative as the
original row, and the complement residues agree at the corank modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (mask mask_at args subst_args)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalDeterminantPrimeIntegral (integerMatrix)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {K : PTm 2}
variable {G i k x b n j f N : PTm q}

def secondAnchor (C : FrameWords) (K : PTm 2) (N x b n j f i : PTm q) :=
  FilteredKeyLookup.anchor (mask K) C.secondPrefix N (args x b n j f) i

ipra_subst secondAnchor [FilteredKeyLookup.subst_anchor,subst_args]

theorem second_anchor_same (N : PTm q)
    (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) (yes : Γ ⊢[PRAAx] neg (inst2 K k x ≐ zero))
    (e : Γ ⊢[PRAAx] C.colors.same i k (args x b n j f)) :
    Γ ⊢[PRAAx] C.secondAnchor K N x b n j f i ≐ C.secondAnchor K N x b n j f k := by
  refine FilteredKeyLookup.same N ?_ ?_ (second_prefix_same e)
  · ipra_rw [mask_at]
    exact on
  · ipra_rw [mask_at]
    exact yes

theorem second_representative (sg : Γ ⊢[PRAAx] symmetric G (two*f))
    (pg : Γ ⊢[PRAAx] positivePivots G (two*f)) (ig : Γ ⊢[PRAAx] integerMatrix G (two*f))
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (ok : Γ ⊢[PRAAx] C.bounded K N x G b n f) (hi : Γ ⊢[PRAAx] lt i N)
    (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    let a := C.secondAnchor K N x b n j f i
    Γ ⊢[PRAAx] lt a N ⋏ neg (inst2 K a x ≐ zero) ⋏
      C.anchor K N x b n j f i ≐ C.anchor K N x b n j f a ⋏ C.initial i a x b n f ⋏
      ResidueWords.agree C.residue n (pairT i x) (pairT a x) (pw (index b n f) j) := by
  intro a
  have on' : Γ ⊢[PRAAx] neg (inst2 (mask K) i (args x b n j f) ≐ zero) := by
    ipra_rw [mask_at]
    exact on
  have r := FilteredKeyLookup.hit C.secondPrefix hi on'
  have enabled : Γ ⊢[PRAAx] neg (inst2 K a x ≐ zero) := by
    ipra_rw [← mask_at K a x b n j f]
    exact r.andE₂.andE₁
  have read := second_prefix_read hb r.andE₂.andE₂
  have first := FilteredKeyLookup.same N on' r.andE₂.andE₁ read.andE₁
  have init := prefix_read sg pg ig hb hf hn (near_at ok hi on) (near_at ok r.andE₁ enabled) read.andE₁
  exact .andI r.andE₁ (.andI enabled (.andI first (.andI init read.andE₂)))

#print axioms second_anchor_same
#print axioms second_representative

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords
