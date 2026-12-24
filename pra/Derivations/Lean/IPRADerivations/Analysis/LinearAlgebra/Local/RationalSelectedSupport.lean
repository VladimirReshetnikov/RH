import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionTest
import IPRADerivations.Foundations.PowerTactics

/-! # Finite box support for selected columns

Choose any radius R with t ≤ R^d. This avoids taking
roots and also handles t = 0. The translated word recovers the column
entry by entry without assumptions on its table encoding. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.PowerTactics (pt_le_of_pw_le_pw)
open RationalColumnHeight (height)
open RationalColumnSearch (read index count index_lt read_index)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {R H t q : PTm n}

theorem balanced_support (hd : Γ ⊢[PRAAx] le one d) (b : Γ ⊢[PRAAx] balanced E d C X)
    (h : Γ ⊢[PRAAx] le (norm E d X) t) (ht : Γ ⊢[PRAAx] le t (pw R d)) :
    Γ ⊢[PRAAx] le (height X d) (C * R) :=
  pt_le_of_pw_le_pw hd (le_congr (.eqRefl _) (pw_mul_bases C R d).eqSymm
    (le_trans b (mul_le_mul_left (pw C d) (le_trans h ht))))

theorem selected_box (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (s : Γ ⊢[PRAAx] selected E e d D C X)
    (h : Γ ⊢[PRAAx] le (norm E d X) t) (ht : Γ ⊢[PRAAx] le t (pw R d))
    (wide : Γ ⊢[PRAAx] le (C * R) H) :
    let k := index X d H
    Γ ⊢[PRAAx] lt k (count d H) ⋏ matEq (read d H k) X d one :=
  .andI (index_lt X d H) (read_index ix (le_trans (balanced_support hd s.andE₁ h ht) wide))

#print axioms balanced_support
#print axioms selected_box

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
