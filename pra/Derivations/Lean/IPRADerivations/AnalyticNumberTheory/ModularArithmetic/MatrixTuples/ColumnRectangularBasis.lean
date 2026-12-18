import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelSpan
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Completing an arbitrary split injection and testing a rectangular kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open GRH.SpreadSingular (vanishes subst_vanishes kernel_image)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k A X : PTm n}

def supplement (p N k A : PTm n) := suffixAt p N k A zero
def extendFrame (p N k A : PTm n) := horizontal p N k A (supplement p N k A)

ipra_subst supplement [subst_suffixAt]
ipra_subst extendFrame [subst_horizontal,subst_supplement]

theorem supplement_basis (hf : Γ ⊢[PRAAx] field p N)
    (hk : Γ ⊢[PRAAx] le k N) (ha : Γ ⊢[PRAAx] lt A (size p N k))
    (h : Γ ⊢[PRAAx] frameTest p N k A ≐ one) :
    let V := extendFrame p N k A
    Γ ⊢[PRAAx] lt (supplement p N k A) (size p N (monus N k)) ⋏ frameTest p N N V ≐ one := by
  have a := basisAt_spec hf.andE₂.andE₂ hk ha (independent_of_frame hf.andE₁ hk h)
    (completion_positive hf.andE₁ hk)
  exact .andI a.andE₁ (frame_of_independent hf (le_refl _) (horizontal_lt (eq_add_of_le hk) ha a.andE₁) a.andE₂)

theorem extendFrame_basis (hf : Γ ⊢[PRAAx] field p N)
    (hk : Γ ⊢[PRAAx] le k N) (ha : Γ ⊢[PRAAx] lt A (size p N k))
    (h : Γ ⊢[PRAAx] frameTest p N k A ≐ one) :
    let V := extendFrame p N k A
    Γ ⊢[PRAAx] basisChange p N V (frameInverse p N N V) := by
  have a := supplement_basis hf hk ha h
  exact .andI (horizontal_lt (eq_add_of_le hk) ha a.andE₁) (frameInverse_spec a.andE₂)

theorem rectangular_kernel_zero (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le k N)
    (hx : Γ ⊢[PRAAx] lt X (pw p k))
    (hz : Γ ⊢[PRAAx] vanishes p N (matrix p N A) zero X ≐ one) :
    Γ ⊢[PRAAx] PackedRectangle.mul p N k one A X ≐ zero := by
  have u := le_trans Common.one_le_two hp
  exact (mul_short _ _ u hk hx).eqSymm.eqTrans
    ((packed_act _ _ _ hp).eqSymm.eqTrans ((kernel_image _ _ _ _ _ hp hz).eqTrans
      ((packed_act _ _ _ hp).eqTrans (PackedRectangle.mul_zero _ _ _ _ u))))

theorem frame_of_kernel (hf : Γ ⊢[PRAAx] field p N) (hk : Γ ⊢[PRAAx] le k N)
    (ha : Γ ⊢[PRAAx] lt A (size p N k))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift k) one) ⟶
      PackedRectangle.mul (Syn.shift p) (Syn.shift N) (Syn.shift k) one (Syn.shift A) (var 0) ≐ zero ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] frameTest p N k A ≐ one := by
  refine frame_of_independent hf hk ha ?_
  unfold independent
  ipra_enter [hx,hz] with [hf,hk] using [subst_matrix,subst_vanishes,subst_field]
  exact (h.allOpen.wk.wk.impE (lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hx)).impE
    (rectangular_kernel_zero hf.andE₁ hk hx hz)

#print axioms supplement_basis
#print axioms extendFrame_basis
#print axioms frame_of_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
