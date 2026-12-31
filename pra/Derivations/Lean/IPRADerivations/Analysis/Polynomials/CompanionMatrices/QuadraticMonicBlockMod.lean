import IPRADerivations.Algebra.QuadraticRectangleMod
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicBlocks
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedColumn
import IPRADerivations.Foundations.SignedActionCongruence

/-! # Regular matrices of congruent polynomials

Over an integral monic quotient, column j of a multiplication matrix
is the action of the fixed power X^j on the coefficient vector.
Consequently the entries respect coefficientwise congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.QuadraticMonicBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.QBody (congr_trans congr_of_eq congr_symm rectMod rect_mod_at subst_rectMod)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicAction (signedEntry signed_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_entry_mod (f g : ZB) (F m i j x y K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (len : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] ZB.sameMod f g m x y K) :
    Γ ⊢[PRAAx] remainder (signedEntry f F m i j x) K ≐ remainder (signedEntry g F m i j y) K := by
  refine (remainder_congr hk (signed_column f F m i j x hf len shape hi hj)).eqTrans
    (.eqTrans ?_ (remainder_congr hk (signed_column g F m i j y hf len shape hi hj)).eqSymm)
  exact ZB.dot_mod hk (.allImpI (.eqRefl _)) e

theorem block_mod (A B : QBody) (F m i j x y K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (len : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      QBody.congr (A.val (var 0) (Syn.shift x)) (B.val (var 0) (Syn.shift y)) (Syn.shift K))) :
    Γ ⊢[PRAAx] QBody.congr (block A F m i j x) (block B F m i j y) K :=
  .andI (signed_entry_mod A.re B.re F m i j x y K hk hf len shape hi hj (.allImpI e.allImpOpen.andE₁))
    (signed_entry_mod A.im B.im F m i j x y K hk hf len shape hi hj (.allImpI e.allImpOpen.andE₂))

theorem regular_mod (A B : QBody) (F m L x y K r s : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (len : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hr : Γ ⊢[PRAAx] lt r (L*m)) (hs : Γ ⊢[PRAAx] lt s (L*m))
    (e : Γ ⊢[PRAAx] rectMod A B K (L*L) m x y) :
    Γ ⊢[PRAAx] QBody.congr ((regular A).cell r s (regularArgs F m L x))
      ((regular B).cell r s (regularArgs F m L y)) K := by
  have i := ZB.rowMajor_index L m r hr
  have j := ZB.rowMajor_index L m s hs
  have hq := Order.mul_add_lt_mul i.andE₁ j.andE₁
  refine congr_trans (congr_of_eq hk (regular_read A F m L x r s))
    (congr_trans (block_mod A B F m _ _ _ _ K hk hf len shape i.andE₂.andE₁ j.andE₂.andE₁ ?_)
      (congr_symm (congr_of_eq hk (regular_read B F m L y r s))))
  ipra_enter [ht] with [e,hq] using [subst_rectMod,subst_pairT,quo,subst_ap2]
  exact rect_mod_at A B _ _ _ _ _ _ _ e hq ht

#print axioms signed_entry_mod
#print axioms block_mod
#print axioms regular_mod

end LeanProofs.IPRA.Analysis.QuadraticMonicBlocks
