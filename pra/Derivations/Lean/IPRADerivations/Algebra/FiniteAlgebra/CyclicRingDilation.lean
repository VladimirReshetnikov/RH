import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRing

/-! # Dilation by a unit on the rational cyclic ring

Pullback of indices preserves addition and commutes with normalization
for every multiplier. A unit fixes the basis at zero and preserves
convolution, giving a ring endomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_small rem_lt)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr)
open LeanProofs.IPRA.Analysis.RationalDivision (recode_eq_of_rationalEq rationalEq_of_eq)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode_congr)
open private dilateBody from IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)} {d u i : PTm n}

private theorem dilate_index (u : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] lt (rem (u*i) d) d :=
  (div_mod_at (x := u*i) (Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi))).andE₂

theorem dilate_add (d u X Y : PTm n) :
    Γ ⊢[PRAAx] dilate d u (rationalAdd d X Y) ≐ rationalAdd d (dilate d u X) (dilate d u Y) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind j hj shifting [d,u,X,Y] using [subst_dilate,subst_rationalAdd]
  exact ipra_chain [
    dilate_at u' _ hj, rational_add_at d' X' Y' _ (dilate_index u' hj),
    ← add_congr (dilate_at u' X' hj) (dilate_at u' Y' hj),
    ← rational_add_at d' _ _ j hj]

theorem dilate_zero (d u : PTm n) :
    Γ ⊢[PRAAx] dilate d u (rationalZero d) ≐ rationalZero d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind j hj shifting [d,u] using [subst_dilate,subst_rationalZero]
  exact ipra_chain [dilate_at u' _ hj, rational_zero_at d' _ (dilate_index u' hj),
    ← rational_zero_at d' j hj]

private theorem unit_delta (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] eqb (rem (u*i) d) zero ≐ eqb i zero := by
  have rz := rem_small (j := zero) hd (le_trans Common.one_le_two hd)
  have uz := (congrAp2 remF (mul_zero u) (.eqRefl d)).eqTrans rz
  ipra_cases eq_or_ne i zero as [same,other] with [hd,hu,hi,rz,uz]
  · have e := (congrAp2 remF (congrMul (.eqRefl u) same) (.eqRefl d)).eqTrans uz
    exact (eqb_of_eq e).eqTrans (eqb_of_eq same).eqSymm
  · refine (eqb_of_ne (.impI (other.wk.impE ?_))).eqTrans (eqb_of_ne other).eqSymm
    exact ipra_chain [← rem_small hd.wk hi.wk,
      Gcd.rem_mul_cancel_of_coprime hu.wk (Prf.hyp0.eqTrans uz.wk.eqSymm), rz.wk]

theorem dilate_basis_zero (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Γ ⊢[PRAAx] dilate d u (rationalBasis d zero) ≐ rationalBasis d zero := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind j hj with [hd,hu] shifting [d,u] using [subst_dilate,subst_rationalBasis,↓Gcd.subst_gcd]
  exact ipra_chain [dilate_at u' _ hj, rational_basis_at d' zero _ (rem_lt hd (u'*j)),
    natCode_congr (unit_delta hd hu hj), ← rational_basis_at d' zero j hj]

namespace CyclicRing

theorem dilate_reduce (d u X : PTm n) :
    Γ ⊢[PRAAx] dilate d u (reduce d X) ≐ reduce d (dilate d u X) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨dilateBody,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind j hj shifting [u,X] using [subst_dilate,subst_reduce]
  exact ipra_chain [
    dilate_at u' _ hj, reduce_at X' (dilate_index u' hj),
    ← recode_eq_of_rationalEq (rationalEq_of_eq (dilate_at u' X' hj)), ← reduce_at _ hj]

theorem dilate_congr (u : PTm n) {X Y : PTm n} (h : Γ ⊢[PRAAx] reduce d X ≐ reduce d Y) :
    Γ ⊢[PRAAx] reduce d (dilate d u X) ≐ reduce d (dilate d u Y) := by
  refine ipra_chain [← dilate_reduce d u X, ?_, dilate_reduce d u Y]
  ipra_congr_app dilate [.eqRefl d,.eqRefl u,h] using [subst_dilate]

def dilation (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    Carrier Γ d →+* Carrier Γ d where
  toFun := Quotient.map (dilate d u) fun _ _ h => dilate_congr (Γ := Γ) (d := d) u h
  map_zero' := of_congr Γ d (dilate_zero d u)
  map_one' := of_congr Γ d (dilate_basis_zero hd hu)
  map_add' a b := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    exact of_congr Γ d (dilate_add d u _ _)
  map_mul' a b := by
    induction a using vector_ind Γ d
    induction b using vector_ind Γ d
    exact of_congr Γ d (dilate_product _ _ hd hu)

theorem of_dilate (X : PTm n) (hd : Γ ⊢[PRAAx] le two d) (hu : Γ ⊢[PRAAx] gcd u d ≐ one) :
    ofVector Γ d (dilate d u X) = dilation hd hu (ofVector Γ d X) := rfl

end CyclicRing

#print axioms dilate_add
#print axioms dilate_zero
#print axioms dilate_basis_zero
#print axioms CyclicRing.dilate_reduce
#print axioms CyclicRing.dilate_congr
#print axioms CyclicRing.dilation
#print axioms CyclicRing.of_dilate

end LeanProofs.IPRA.Algebra.FiniteAlgebra
