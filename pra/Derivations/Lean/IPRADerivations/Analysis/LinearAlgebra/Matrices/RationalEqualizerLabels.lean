import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerRank

/-! # Corank labels of a restricted equalizer

The restriction omits at most one dimension. If the maps agree,
the full-domain case has label zero and the other case has label
at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G A B m k X C w s r c d e : PTm n}

def restrictionData (G A B m k X C w s r c d e : PTm n) :=
  le one w ⋏ le e one ⋏
  matEq (matMul (matSub A B m (w*k)) C m (w*k) s) X m s ⋏
  s+w*e ≐ w*d ⋏ nullity G (matSub A B m (w*k)) m (w*k) ≐ w*r ⋏
  nullity G X m s ≐ w*c

ipra_subst restrictionData

theorem label_bound (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] restrictionData G A B m k X C w s r c d e) :
    Γ ⊢[PRAAx] le d (c+monus k r+one) ⋏ le (monus d c) (monus k r+e) := by
  unfold restrictionData at h
  ipra_rcases h as ⟨hw,he,fac,width,ker,res⟩
  have rank := equalizer_codimension sym piv hw fac width ker res
  exact .andI (le_trans rank (add_le_add_left _ he))
    (Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) rank))

theorem label_cases (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] restrictionData G A B m k X C w s r c d e)
    (full : Γ ⊢[PRAAx] matEq A B m (w*k) ⟶ e ≐ zero) :
    let i := monus k r
    let j := monus d c
    Γ ⊢[PRAAx] (i ≐ zero ⋏ j ≐ zero) ⋎ (le one i ⋏ le j (i+one)) := by
  intro i j
  have bound := (label_bound sym piv h).andE₂
  have he := h.andE₂.andE₁
  have eq := (full_equalizer sym piv h.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁).andE₁
  ipra_rcases eq_or_ne i zero as z | ne with [bound,he,eq,full]
  · have dropped := full.impE (eq.impE z)
    exact .orI₁ (.andI z (le_antisymm
      (le_congr (.eqRefl _) ((congrAdd z dropped).eqTrans (zero_add _)) bound) (zero_le _)))
  exact .orI₂ (.andI (OrderTactics.one_le_of_ne_zero ne) (le_trans bound (add_le_add_left _ he)))

theorem equal_label (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] restrictionData G A B m k X C w s r c d e)
    (same : Γ ⊢[PRAAx] matEq A B m (w*k)) :
    Γ ⊢[PRAAx] le (monus d c) one := by
  have eq := (full_equalizer sym piv h.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁).andE₂.impE same
  exact le_trans (le_congr (.eqRefl _) ((congrAdd eq (.eqRefl e)).eqTrans (zero_add e))
    (label_bound sym piv h).andE₂) h.andE₂.andE₁

#print axioms label_bound
#print axioms label_cases
#print axioms equal_label

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
