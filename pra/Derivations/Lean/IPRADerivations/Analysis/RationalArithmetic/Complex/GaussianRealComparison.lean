import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! Compare real coordinates of two Gaussian rationals with a common denominator.
The coordinates can be represented by signed numerators before normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.Analysis.GaussianRealComparison

open_ipra
open GaussianRationalHorner (scalar_congr scalar_add_same scalar_rescale)
open GaussianRationalMetric (qsub comparison_of_cleared)
open RationalArithmetic (represents)
open RationalArgmin (rationalLE)
open GaussianPositiveRealArithmetic (positive)
open PolynomialBisection (zle_scale_cancel)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reads (q : PTm n) (a : ZT n) (D : PTm n) := RationalArithmetic.represents (fstT q) a D

ipra_subst reads [RationalArithmetic.subst_represents]

theorem change_read {q r D : PTm n} {a b : ZT n}
    (e : Γ ⊢[PRAAx] q ≐ r) (v : ZT.toZ Γ a = ZT.toZ Γ b)
    (h : Γ ⊢[PRAAx] reads q a D) : Γ ⊢[PRAAx] reads r b D :=
  scalar_congr (congrFst e) (ZT.derive v) (.eqRefl _) h

theorem compare (q r D : PTm n) (a b : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] reads q a D) (hb : Γ ⊢[PRAAx] reads r b D)
    (h : Γ ⊢[PRAAx] positive (qsub q r)) :
    Γ ⊢[PRAAx] zle b a := by
  let c := fstT (qsub q r)
  have neg : Γ ⊢[PRAAx] reads (GaussianRationalMetric.qnegative r) (-b) D :=
    scalar_congr (fst_pair _ _).eqSymm (ZT.derive rfl) (.eqRefl _)
      (RationalRepresentations.represents_negative _ _ _ hb)
  have value : Γ ⊢[PRAAx] RationalArithmetic.represents c (a + -b) D :=
    scalar_congr (fst_pair _ _).eqSymm (ZT.derive rfl) (.eqRefl _) (scalar_add_same _ _ _ _ _ hd ha neg)
  have sign : Γ ⊢[PRAAx] le (numeratorOf c).neg (numeratorOf c).pos := h.andE₂
  have e := ZT.toZ_eq value
  apply zle_scale_cancel (RationalArgmin.denominator_positive c)
  apply zle_of_toZ (monus (numeratorOf c).pos (numeratorOf c).neg*D)
  have p := natEq (eq_add_of_le sign)
  simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at e ⊢
  simp only [ZT.toZ,Q.mk_mul,Q.mk_add,
    map_mul,map_add] at e p ⊢
  linear_combination -e - Groth.ι (Q.mk Γ D)*p

/-- Rescale the signed reading of a natural numerator. -/
theorem scale (q a E F : PTm n) (h : Γ ⊢[PRAAx] reads q (ZT.ofNat a) E) :
    Γ ⊢[PRAAx] reads q (ZT.ofNat (a*F)) (E*F) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (scalar_rescale _ _ _ _ h)
  exact ZT.derive (by rw [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,ZT.toZ_ofNat,Q.mk_mul,map_mul])

/-- Compare two rational values using Gaussian readings at independent denominators
and cancel a common positive multiplicity. -/
theorem transfer (A B q r a b E F G : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] represents A (ZT.ofNat a) E) (hb : Γ ⊢[PRAAx] represents B (ZT.ofNat b) F)
    (hq : Γ ⊢[PRAAx] reads q (ZT.ofNat (G*a)) E)
    (hr : Γ ⊢[PRAAx] reads r (ZT.ofNat (G*b)) F)
    (h : Γ ⊢[PRAAx] positive (qsub r q)) :
    Γ ⊢[PRAAx] rationalLE A B := by
  have k : Γ ⊢[PRAAx] reads r (ZT.ofNat ((G*b)*E)) (E*F) :=
    scalar_congr (.eqRefl _) (ZT.derive rfl) (mul_comm F E) (scale r _ F E hr)
  have u : Γ ⊢[PRAAx] le ((G*a)*F+zero) ((G*b)*E+zero) :=
    GaussianRealComparison.compare r q (E*F) _ _ (Common.one_le_mul _ _ hE hF) k (scale q _ E F hq) h
  apply comparison_of_cleared _ _ _ _ _ _ hE hF ha hb
  apply Common.mul_cancel_le hG
  exact le_congr (by ipra_ring) (by ipra_ring) u

#print axioms compare
#print axioms transfer

end LeanProofs.IPRA.Analysis.GaussianRealComparison
