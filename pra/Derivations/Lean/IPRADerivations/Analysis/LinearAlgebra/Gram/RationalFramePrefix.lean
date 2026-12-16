import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameWordCount

/-! # The part of a frame color that fixes the lift class

The cell rank, product columns and lift residues can be read before
comparing the remaining frame data. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalDeterminantPrimeIntegral (integerMatrix)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {G i k x b n j f z : PTm q}

def «prefix» (C : FrameWords) : PTm 2 :=
  pairT C.colors.cellRank (pairT C.colors.products C.colors.lift)

def initial (C : FrameWords) (i k x b n f : PTm q) :=
  inst2 C.cellRank i x ≐ inst2 C.cellRank k x ⋏
    same C.products (n*n) (pairT i x) (pairT k x) (two*f) ⋏
    ResidueWords.agree C.lift n (pairT i x) (pairT k x) (index b n f)

ipra_subst initial [subst_same,ResidueWords.subst_agree,subst_index]

theorem prefix_at (C : FrameWords) (i z : PTm q) :
    inst2 C.prefix i z = pairT (inst2 C.colors.cellRank i z)
      (pairT (inst2 C.colors.products i z) (inst2 C.colors.lift i z)) := by
  simp only [«prefix»,inst2,subst_pairT]

theorem prefix_same (eq : Γ ⊢[PRAAx] C.colors.same i k z) :
    Γ ⊢[PRAAx] inst2 C.prefix i z ≐ inst2 C.prefix k z := by
  rw [prefix_at,prefix_at]
  exact Common.congrPairT eq.andE₁ (Common.congrPairT eq.andE₂.andE₁ eq.andE₂.andE₂.andE₁)

theorem prefix_read (sg : Γ ⊢[PRAAx] symmetric G (two*f)) (pg : Γ ⊢[PRAAx] positivePivots G (two*f))
    (ig : Γ ⊢[PRAAx] integerMatrix G (two*f)) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] C.near i x G b n f) (hk : Γ ⊢[PRAAx] C.near k x G b n f)
    (eq : Γ ⊢[PRAAx] inst2 C.prefix i (args x b n j f) ≐ inst2 C.prefix k (args x b n j f)) :
    Γ ⊢[PRAAx] C.initial i k x b n f := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have Q : Γ ⊢[PRAAx] le one (index b n f) := pw_one_le pos _
  rw [prefix_at,prefix_at] at eq
  have cell := (fst_pair _ _).eqSymm.eqTrans eq.fstE
  have tail := (snd_pair _ _).eqSymm.eqTrans eq.sndE
  have prod := (fst_pair _ _).eqSymm.eqTrans tail.fstE
  have lift := (snd_pair _ _).eqSymm.eqTrans tail.sndE
  refine .andI ?_ (.andI ?_ ?_)
  · exact (rank_at C i x b n j f).eqSymm.eqTrans (cell.eqTrans (rank_at C k x b n j f))
  · exact series_injective sg pg ig (pw_one_le pos _) (FrameColors.product_gap hb hf hn)
      hi.andE₁ hk.andE₁ ((products_at C i x b n j f).eqSymm.eqTrans
        (prod.eqTrans (products_at C k x b n j f)))
  exact ResidueWords.agree_of_code Q ((lift_at C i x b n j f).eqSymm.eqTrans
    (lift.eqTrans (lift_at C k x b n j f)))

#print axioms prefix_same
#print axioms prefix_read

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords
