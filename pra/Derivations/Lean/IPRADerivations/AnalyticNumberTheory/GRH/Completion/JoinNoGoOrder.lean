import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotBox
import IPRADerivations.Core.InductTactics

/-!
# Lower bounds for nonnegative real Gaussian rationals and their finite sums

`GaussianRationalLowerBounds.lower q A B` says `|q| ≥ A/B` (a comparison of squared norms). For a
canonical Gaussian rational on the nonnegative real axis (`positive q`) the norm is the value, so
lower bounds add. This module supplies the order facts needed to bound a positive finite quadrature
from below:

* `lower_of_scalar`: `q ≥ A/B` from one natural representation `fstT q = S/D` and `A D ≤ B S`;
* `cleared_of_lower`: conversely `A · den ≤ B · num` for the reduced real part of `q`;
* `lower_add`: `q ≥ A/B` and `r ≥ C/B` give `q + r ≥ (A + C)/B` for nonnegative reals;
* `lower_mono`: `q ≥ A/B` and `A'/B' ≤ A/B` give `q ≥ A'/B'`;
* `lower_radius`, `lower_one`, `lower_zero`: the rational point `X/Y`, the unit, the bound `0`;
* `lower_sum`: if every term of a nonnegative finite sum of products (a body of the form
  `qmul u v`) is at least `A/B`, the sum of the first `N` terms is at least `N A / B`;
* `lower_exp_prefix`: the truncated exponential `E_(d+1)(a) = ∑_(j ≤ d) a^j/j!` of a nonnegative
  real `a` is at least one.

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoOrder

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open RationalGaussianEmbedding (native axis canonical_axis_roundtrip embed_from_representation)
open GaussianPositiveRealArithmetic (positive numerator natural_representation positiveTerms positive_add
  positive_multiply positive_sum positive_term positive_inverse_factorial positive_power)
open GaussianRationalHorner (canonical represents qadd qmul qadd_canonical qmul_canonical subst_qmul)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared lower_congr subst_lower)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_numerator_norm)
open GaussianRationalFiniteSum (sum sum_canonical sum_shift_first)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at inverseFactorial inverse_factorial_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Natural representations on the nonnegative axis -/

theorem native_norm (N : PTm n) :
    Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (native (ZT.ofNat N)) ≐ N*N := by
  apply deriveNat
  simp only [native, ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- A rational representation of the real part of a canonical axis point is a Gaussian one. -/
theorem axis_represents (x S D : PTm n) (hc : Γ ⊢[PRAAx] canonical x) (hax : Γ ⊢[PRAAx] axis x)
    (hr : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT x) (ZT.ofNat S) D) :
    Γ ⊢[PRAAx] represents x (native (ZT.ofNat S)) D :=
  GaussianRationalHorner.represents_congr (canonical_axis_roundtrip x hc hax)
    (GaussianRootAlgebra.equal_of_code (.eqRefl _)) (.eqRefl _)
    (embed_from_representation (fstT x) (ZT.ofNat S) D hr)

/-- **A lower bound from one natural representation** `fstT x = S/D`: `A D ≤ B S` gives `x ≥ A/B`. -/
theorem lower_of_scalar (x S D A B : PTm n) (hc : Γ ⊢[PRAAx] canonical x) (hax : Γ ⊢[PRAAx] axis x)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT x) (ZT.ofNat S) D)
    (h : Γ ⊢[PRAAx] le (A*D) (B*S)) : Γ ⊢[PRAAx] lower x A B := by
  exact lower_from_representation x _ D A B hD hB (axis_represents x S D hc hax hr)
    (le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (B*S)*(B*S) ≐ B*B*(S*S)).eqTrans
      (congrMul (.eqRefl _) (native_norm S)).eqSymm) (Common.mul_le_mul h h))

/-- **The cleared form of a lower bound** of a canonical nonnegative real. -/
theorem cleared_of_lower (x A B : PTm n) (hc : Γ ⊢[PRAAx] canonical x) (hx : Γ ⊢[PRAAx] positive x)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] lower x A B) :
    Γ ⊢[PRAAx] le (A*denominatorOf (fstT x)) (B*numerator (fstT x)) := by
  let D := denominatorOf (fstT x); let S := numerator (fstT x)
  have c := lower_to_cleared x _ D A B (RationalArgmin.denominator_positive _) hB
    (axis_represents x S D hc hx.andE₁ (natural_representation (fstT x) hx.andE₂)) h
  exact Common.le_of_sq_le (le_congr (by ipra_ring)
    ((congrMul (.eqRefl _) (native_norm S)).eqTrans (by ipra_ring)) c)

/-! ### Closure -/

/-- **Lower bounds of nonnegative reals add.** -/
theorem lower_add (q r A C B : PTm n) (hq : Γ ⊢[PRAAx] canonical q) (hr : Γ ⊢[PRAAx] canonical r)
    (pq : Γ ⊢[PRAAx] positive q) (pr : Γ ⊢[PRAAx] positive r) (hB : Γ ⊢[PRAAx] le one B)
    (lq : Γ ⊢[PRAAx] lower q A B) (lr : Γ ⊢[PRAAx] lower r C B) :
    Γ ⊢[PRAAx] lower (qadd q r) (A+C) B := by
  let a := fstT q
  let b := fstT r
  let Na := numerator a
  let Nb := numerator b
  let Da := denominatorOf a
  let Db := denominatorOf b
  have ca : Γ ⊢[PRAAx] le (A*Da) (B*Na) := cleared_of_lower q A B hq pq hB lq
  have cb : Γ ⊢[PRAAx] le (C*Db) (B*Nb) := cleared_of_lower r C B hr pr hB lr
  have radd := RationalRepresentations.represents_add a b _ _ Da Db
    (natural_representation a pq.andE₂) (natural_representation b pr.andE₂)
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (qadd q r)) (ZT.ofNat (Na*Db+Nb*Da)) (Da*Db) := by
    apply GaussianRationalHorner.scalar_congr (fst_pair _ _).eqSymm _ (.eqRefl _) radd
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_add,Q.mk_mul,map_add,map_mul]
    rfl
  have hDa : Γ ⊢[PRAAx] le one Da := RationalArgmin.denominator_positive _
  have hDb : Γ ⊢[PRAAx] le one Db := RationalArgmin.denominator_positive _
  exact lower_of_scalar (qadd q r) (Na*Db+Nb*Da) (Da*Db) (A+C) B (qadd_canonical q r)
    (positive_add q r pq pr).andE₁ (Common.one_le_mul _ _ hDa hDb) hB rep
    (by ipra_le 𝔞 Db*sl ca+𝔞 Da*sl cb)

/-- **Weakening a lower bound**: `A'/B' ≤ A/B`. -/
theorem lower_mono (q A B A' B' : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hB' : Γ ⊢[PRAAx] le one B')
    (h : Γ ⊢[PRAAx] lower q A B) (hAB : Γ ⊢[PRAAx] le (A'*B) (A*B')) : Γ ⊢[PRAAx] lower q A' B' := by
  let E := rawDen q
  let N := ComplexLogarithmRemainder.normSq (rawGaussian q)
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive q
  have c : Γ ⊢[PRAAx] le (A*A*(E*E)) (B*B*N) := lower_to_cleared q _ E A B hE hB (raw_represents q) h
  have sq := Common.mul_le_mul hAB hAB
  have step : Γ ⊢[PRAAx] le ((B*B)*(A'*A'*(E*E))) ((B*B)*(B'*B'*N)) := by
    ipra_le sl sq*(𝔞 E*𝔞 E)+𝔞 B'*𝔞 B'*sl c
  exact lower_from_representation q _ E A' B' hE hB' (raw_represents q)
    (Common.mul_cancel_le (Common.one_le_mul _ _ hB hB) step)

/-- The rational point `X/Y` is at least `A/B` when `A Y ≤ B X`. -/
theorem lower_radius (X Y A B : PTm n) (hY : Γ ⊢[PRAAx] le one Y) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (A*Y) (B*X)) : Γ ⊢[PRAAx] lower (radiusPoint X Y) A B := by
  have sq := Common.mul_le_mul h h
  exact lower_from_representation _ _ Y A B hY hB (radius_represents X Y hY)
    (le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (B*X)*(B*X) ≐ B*B*(X*X)).eqTrans
      (congrMul (.eqRefl _) (radius_numerator_norm X)).eqSymm) sq)

/-- Every value is at least `0`. -/
theorem lower_zero (q B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] lower q zero B :=
  lower_from_representation q _ (rawDen q) zero B (raw_den_positive q) hB (raw_represents q)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] zero ≐ zero*zero*(rawDen q*rawDen q)) (.eqRefl _) (zero_le _))

theorem lower_one : Γ ⊢[PRAAx] lower (GaussianRationalReciprocal.qone : PTm n) one one :=
  lower_radius one one one one (le_refl one) (le_refl one) (le_refl _)

/-! ### Finite sums -/

/-- The induction formula of `lower_sum`. -/
def sumLaw (u v : PTm 2) (N y A B k : PTm n) : Fm PTm n :=
  le k N ⟶ lower (sum (qmul u v) k y) (k*A) B
ipra_subst sumLaw [GaussianRationalFiniteSum.subst_sum, subst_lower]

/-- The terms of a body `qmul u v` with a lower bound `A/B` on the first `N` nodes. -/
def lowerTerms (t : PTm 2) (N y A B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ lower (inst2 t (var 0) (Syn.shift y)) (Syn.shift A) (Syn.shift B))
ipra_subst lowerTerms [Syn.subst_shift, Syn.shift_subst]

theorem lower_term (t : PTm 2) (N y A B i : PTm n) (h : Γ ⊢[PRAAx] lowerTerms t N y A B)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] lower (inst2 t i y) A B := by
  ipra_elim h at i with [hi] using [lowerTerms]

/-- **A sum of `N` nonnegative terms, each at least `A/B`, is at least `N A / B`.** -/
theorem lower_sum (u v : PTm 2) (N y A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hpos : Γ ⊢[PRAAx] positiveTerms (qmul u v) N y) (hlow : Γ ⊢[PRAAx] lowerTerms (qmul u v) N y A B) :
    Γ ⊢[PRAAx] lower (sum (qmul u v) N y) (N*A) B := by
  ipra_induct_upto N (by simp [lower, RationalArgmin.rationalLE, le_QF])
  · exact lower_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (zero_mul _).eqSymm (.eqRefl _)
      (lower_zero _ _ hB)
  · ipra_step [ih, hlt] with [hpos, hlow, hB]
    exact lower_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm (by ipra_ring) (.eqRefl _)
      (lower_add _ _ _ _ _ (sum_canonical _ _ _) (by simp only [inst2, subst_qmul]; exact qmul_canonical _ _)
        (positive_sum (qmul u v) (var 0) _
          (FinitePolePilotTail.positive_terms_mono _ _ _ _ (le_of_lt hlt) hpos))
        (positive_term _ _ _ (var 0) hpos hlt) hB ih (lower_term _ _ _ _ _ (var 0) hlow hlt))

/-! ### The truncated exponential of a nonnegative real -/

/-- **`E_(d+1)(a) ≥ 1`** for a nonnegative real `a`. -/
theorem lower_exp_prefix (a d : PTm n) (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] lower (sum scalarBody (succ d) a) one one := by
  have first : Γ ⊢[PRAAx] inst2 scalarBody zero a ≐ GaussianRationalReciprocal.qone := by
    rw [scalar_body_at]
    exact (GaussianRationalSyntheticDivision.qmul_congr (inverse_factorial_zero (Γ := Γ))
      (GaussianRationalReciprocal.power_zero a)).eqTrans
      (GaussianPolynomialDeterminantTerms.one_mul_canonical _ GaussianRationalSyntheticDivision.qone_canonical)
  have pfirst : Γ ⊢[PRAAx] positive (inst2 scalarBody zero a) := by
    rw [scalar_body_at]; exact positive_multiply _ _ (positive_inverse_factorial _) (positive_power _ _ ha)
  have prest : Γ ⊢[PRAAx] positive (sum (shiftBody scalarBody) d a) := by
    apply positive_sum; ipra_enter [_hi] with [ha]; rw [inst2_shiftBody, scalar_body_at]
    exact positive_multiply _ _ (positive_inverse_factorial _) (positive_power _ _ ha)
  exact lower_congr (sum_shift_first scalarBody d a).eqSymm (add_zero one) (.eqRefl _)
    (lower_add _ _ one zero one (by rw [scalar_body_at]; exact qmul_canonical _ _) (sum_canonical _ _ _)
      pfirst prest (le_refl one) (lower_congr first.eqSymm (.eqRefl _) (.eqRefl _) lower_one)
      (lower_zero _ _ (le_refl one)))

#print axioms lower_add
#print axioms lower_mono
#print axioms lower_sum
#print axioms lower_exp_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoOrder
