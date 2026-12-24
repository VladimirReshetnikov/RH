import IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalUnitPermutation
import IPRADerivations.Core.BindTactic

/-! # Multiplication of cyclic indices by a unit

The new coefficient at i is the old coefficient at u i modulo d.
For a unit u this permutation respects the cyclic product. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub modSub_lt rem_add_modSub modSub_mod_right modSub_add_cancel)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (sequence sequence_decode subst_sequence entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open RationalAlgebra (multiply_congr)
open private cyclicConvRationalBody cyclicConvRationalBody_at from
  IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u i : PTm n}

private def dilateBody : PTm 2 :=
  entry (sndT (sndT (var 1)))
    (rem (fstT (sndT (var 1)) * var 0) (fstT (var 1)))

def dilate (d u X : PTm n) := sequence dilateBody d (pairT d (pairT u X))
ipra_subst dilate [subst_sequence,subst_pairT]

theorem dilate_at (u X : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (dilate d u X) i ≐ entry X (rem (u*i) d) := by
  refine (sequence_decode dilateBody hi).eqTrans ?_
  ipra_eval [dilateBody,subst_entry,rem]

theorem dilate_comp (u v X : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] dilate d u (dilate d v X) ≐ dilate d (u*v) X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody,_,rfl⟩ ⟨dilateBody,_,rfl⟩ ?_
  ipra_bind j hj with [hd] shifting [d,u,v,X] using [subst_dilate]
  have hp := Common.pos_of_one_le hd
  have h := (div_mod_at (x := u'*j) hp).andE₂
  have e := Division.rem_mul_congr_all (.eqRefl (rem v' d'))
    (Division.rem_idempotent (x := u'*j) hp)
  refine ipra_chain [dilate_at u' (dilate d' v' X') hj, dilate_at v' X' h,
    entry_congr (.eqRefl X') e, entry_congr (.eqRefl X') ?_, ← dilate_at (u'*v') X' hj]
  exact congrAp2 remF ((mul_assoc v' u' j).eqSymm.eqTrans
    (congrMul (mul_comm v' u') (.eqRefl j))) (.eqRefl d')

/-- Dilation commutes with subtraction of cyclic indices for every multiplier. -/
theorem dilate_modSub (u c i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] modSub d (rem (u*c) d) (rem (u*i) d) ≐ rem (u*modSub d c i) d := by
  have hp := Common.pos_of_one_le hd
  have h : Γ ⊢[PRAAx] rem (u*i + rem (u*modSub d c i) d) d ≐ rem (u*c) d :=
    ipra_chain [
      Division.rem_add_congr_all (.eqRefl (rem (u*i) d))
        (Division.rem_idempotent (x := u*modSub d c i) hp),
      congrAp2 remF (mul_add u i (modSub d c i)).eqSymm (.eqRefl d),
      Division.rem_mul_congr_all (.eqRefl (rem u d)) (rem_add_modSub hp c i)]
  refine (modSub_mod_right hp (rem (u*c) d) (u*i)).eqTrans ?_
  refine Prf.eqTrans ?_ (modSub_add_cancel hp (u*i) (rem (u*modSub d c i) d) (div_mod_at hp).andE₂)
  ipra_congr_app modSub [.eqRefl d,h.eqSymm,.eqRefl (u*i)] using [subst_modSub]

theorem dilate_conv (X Y c : PTm n) (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] cyclicConvRational d (rem (u*c) d) X Y ≐
      cyclicConvRational d c (dilate d u X) (dilate d u Y) := by
  unfold cyclicConvRational
  refine RationalUnitPermutation.sum_eq_of_unit cyclicConvRationalBody cyclicConvRationalBody
    d u _ _ hd hu ?_
  ipra_bind j hj with [hd] shifting [d,u,X,Y,c] using [subst_pairT,subst_dilate,rem]
  have h1 := le_trans Common.one_le_two hd
  have hs := modSub_lt (Common.pos_of_one_le h1) c' j
  exact ipra_chain [
    cyclicConvRationalBody_at d' (rem (u'*c') d') X' Y' (rem (u'*j) d'),
    multiply_congr (dilate_at u' X' hj).eqSymm
      ((entry_congr (.eqRefl Y') (dilate_modSub u' c' j h1)).eqTrans (dilate_at u' Y' hs).eqSymm),
    ← cyclicConvRationalBody_at d' c' (dilate d' u' X') (dilate d' u' Y') j]

theorem dilate_product (X Y : PTm n) (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] dilate d u (rationalProduct (cyclicTensor d) d X Y) ≐
      rationalProduct (cyclicTensor d) d (dilate d u X) (dilate d u Y) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind c hc with [hd,hu] shifting [d,u,X,Y] using [subst_dilate,subst_rationalProduct,
    subst_cyclicTensor,↓Gcd.subst_gcd]
  have hp := Common.pos_of_one_le (le_trans Common.one_le_two hd)
  have h := (div_mod_at (x := u'*c) hp).andE₂
  exact ipra_chain [dilate_at u' _ hc, cyclic_product_at_conv d' X' Y' _ h,
    dilate_conv X' Y' c hd hu, ← cyclic_product_at_conv d' _ _ c hc]

#print axioms dilate_at
#print axioms dilate_comp
#print axioms dilate_modSub
#print axioms dilate_conv
#print axioms dilate_product

end LeanProofs.IPRA.Algebra.FiniteAlgebra
