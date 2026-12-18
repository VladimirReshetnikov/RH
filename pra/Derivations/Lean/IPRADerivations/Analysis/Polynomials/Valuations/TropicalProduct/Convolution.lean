import IPRADerivations.Analysis.Polynomials.Valuations.SymmetricLoss
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics

/-!
# Min-plus convolution of valuation lists

The list of minima along Cauchy diagonals represents a product in
the min-plus semiring. At a fixed slope the minimum weight of the
product is the sum of the minimum weights. The last minimizer is
at least the sum of the two last minimizers, even for infinite
values. No realization of the coefficients in a field is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.TropicalProduct

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N d i j k : PTm n}

def list : PTm 2 := entry (var 1) (var 0)

private def coeff (f g : PTm 2) : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  cauchyMin f g (var 0) (fstT a) (sndT a) (fstT b) (sndT b)

def convolution (f g : PTm 2) (M N x y : PTm n) :=
  sequence (coeff f g) (M+N) (pairT (pairT M N) (pairT x y))
ipra_subst convolution [subst_sequence]

theorem list_at (X i : PTm n) : Γ ⊢[PRAAx] inst2 list i X ≐ entry X i := by
  ipra_eval [list,subst_entry]

theorem convolution_at (f g : PTm 2) (x y : PTm n) (hk : Γ ⊢[PRAAx] lt k (M+N)) :
    Γ ⊢[PRAAx] inst2 list k (convolution f g M N x y) ≐ cauchyMin f g k M N x y := by
  refine (list_at _ _).eqTrans ((sequence_decode _ hk).eqTrans ?_)
  ipra_eval [coeff,subst_cauchyMin]

private theorem lower (f g : PTm 2) (M N x y s : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f M x s d) (gaussVal g N y s d))
      (gaussVal list (M+N) (convolution f g M N x y) s d) := by
  refine gaussVal_ge _ _ _ _ ?_
  ipra_enter [hk] with [hd] using
    [subst_valLE,subst_valAdd,subst_gaussVal,subst_gaussWeight,subst_convolution]
  exact gaussVal_cauchy_ge _ _ _ _ _ _ _ _ hd
    (valEq_of_eq (convolution_at _ _ _ _ hk)).andE₂

private theorem fraction (i j s : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valLE (valFin ((i+j)*s) d) (valAdd (valFin (i*s) d) (valFin (j*s) d)) :=
  valLE_trans (valLE_valFin _ _ _ _ hd (Common.one_le_mul _ _ hd hd)
    (by ipra_le sl (le_refl zero))) (valAdd_valFin _ _ _ _ hd hd).andE₂

private theorem in_range (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (i+j) (M+N) := by
  ipra_le sl hi + sl (le_of_lt hj)

theorem convolution_weight (f g : PTm 2) (x y s : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] valLE (gaussWeight list (i+j) (convolution f g M N x y) s d)
      (valAdd (gaussWeight f i x s d) (gaussWeight g j y s d)) :=
  SymmetricLoss.pair (valLE_trans (valEq_of_eq (convolution_at _ _ _ _ (in_range hi hj))).andE₁
    (cauchyMin_le_term _ _ _ _ hi hj)) (fraction _ _ _ hd)

theorem convolution_bounds (f g : PTm 2) (x y s : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N) :
    let P := convolution f g M N x y
    Γ ⊢[PRAAx] valEq (gaussVal list (M+N) P s d)
      (valAdd (gaussVal f M x s d) (gaussVal g N y s d)) ⋏
      le (gaussMaxIdx f M x s d + gaussMaxIdx g N y s d) (gaussMaxIdx list (M+N) P s d) := by
  let P := convolution f g M N x y
  let k := gaussMaxIdx f M x s d + gaussMaxIdx g N y s d
  have hi := gaussMaxIdx_lt f x s d hM
  have hj := gaussMaxIdx_lt g y s d hN
  have h := in_range hi hj
  have a := valLE_trans (convolution_weight f g x y s hd hi hj)
    (valAdd_mono (gaussVal_eq_maxIdx _ _ _ _ hM).andE₂ (gaussVal_eq_maxIdx _ _ _ _ hN).andE₂)
  have b := lower f g M N x y s hd
  refine .andI (.andI (valLE_trans (gaussVal_le_weight _ _ _ _ h) a) b) ?_
  ipra_cases lt_or_le (gaussMaxIdx list (M+N) P s d) k as [bad,ok] with [a,b,h]
  · exact (valLE_and_valLT_absurd (valLE_trans a b) (gaussMaxIdx_strict_after _ _ _ _ bad h)).botE _
  · exact ok

#print axioms convolution_weight
#print axioms convolution_bounds

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.TropicalProduct
