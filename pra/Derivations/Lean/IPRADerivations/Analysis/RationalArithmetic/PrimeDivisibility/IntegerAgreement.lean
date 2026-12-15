import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds
import IPRADerivations.Core.RewriteTactics

/-! # Rational agreement of integer representatives

A divisibility check on the signed difference suffices for the
normalized rational codes. Apply it to natural representatives of
signed pairs and to ordinary remainders. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_integer (a : ZT n) :
    Γ ⊢[PRAAx] normalize a one ≐ integerCode a := by
  apply normalize_integer _ _ _ (le_refl _)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.one_mul]

theorem agree_integers (p k : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] dvd (pw p k) (zabs (a-b))) :
    Γ ⊢[PRAAx] agreesAt p k (normalize a one) (normalize b one) := by
  have r := RationalRepresentations.represents_add _ _ _ _ _ _
    (normalize_preserves_value (Γ := Γ) a one (le_refl one))
    (RationalRepresentations.represents_negative _ _ _ (normalize_preserves_value b one (le_refl one)))
  refine sDivisible_of_represents hp (RationalArithmetic.add_guard _ _)
    (Common.one_le_mul _ _ (le_refl one) (le_refl one)) ?_ (dvd_congr (zabs_congr ?_) h) r
  · ipra_rw [one_mul]
    exact not_dvd_one hp.andE₁
  · simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat,Q.mk_one,map_one]
    ring

/-- Represent a − b by a + (q − 1)b. Neither component is required to vanish. -/
def pairRepresentative (q z : PTm n) := fstT z + monus q one * sndT z
ipra_subst pairRepresentative

theorem pair_difference_multiple (q z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let a : ZT n := ⟨fstT z,sndT z⟩
    Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat (pairRepresentative q z) - a)) := by
  intro a
  have eq : ZT.toZ Γ (ZT.ofNat (pairRepresentative q z) - a) =
      ZT.toZ Γ (ZT.ofNat q * ZT.ofNat (sndT z)) := by
    have r := natEq (eq_add_of_le hq)
    simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [a,ZT.toZ,pairRepresentative,Q.mk_mul,Q.mk_add,Q.mk_one,map_mul,map_add,map_one] at r ⊢
    linear_combination -Groth.ι (Q.mk Γ (sndT z))*r
  exact dvd_of_eq' (Common.pos_of_one_le hq) ((zabs_congr eq).eqTrans (zabs_scale _ _))

theorem pair_agreement (p k z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (natCode (pairRepresentative (pw p k) z))
      (integerCode (⟨fstT z,sndT z⟩ : ZT n)) :=
  agree_congr (.eqRefl _) (normalized_integer _) (agree_integers p k _ _ hp
    (pair_difference_multiple _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)))

theorem agree_remainder (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (natCode (rem t (pw p k))) (natCode t) := by
  let q := pw p k
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have div := natEq (div_mod_at (x := t) (Common.pos_of_one_le hq)).andE₁
  have e : ZT.toZ Γ (ZT.ofNat (rem t q) - ZT.ofNat t) =
      ZT.toZ Γ (ZT.ofNat q * -(ZT.ofNat (quo t q))) := by
    simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat]
    simp only [q,Q.mk_add,Q.mk_mul,map_add,map_mul] at div ⊢
    linear_combination -div
  exact agree_integers p k _ _ hp (dvd_of_eq' (Common.pos_of_one_le hq)
    ((zabs_congr e).eqTrans (zabs_scale _ _)))

#print axioms normalized_integer
#print axioms agree_integers
#print axioms pair_difference_multiple
#print axioms pair_agreement
#print axioms agree_remainder

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
