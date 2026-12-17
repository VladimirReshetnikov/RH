import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueEquation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Core.InductTactics

/-!
# Prime-adic vector valuation floors and half-precision descent

General `p`-adic valuation lower bounds on rational vectors (`vectorAtLeast`),
preservation under multiplication by `p`-integral finite-algebra elements,
one-power cancellation along `X V · X^{D-1} V = p V`, finite-sum descent
through rational linear combinations, lossless integral linear functionals,
and coordinatewise half-precision cleared congruences (`2d -> d`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr sequence
  subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_one)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding (basisProductEntry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (subst_data)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_represents)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalPrimeDivisibility (nat_integral agreesAt subst_agreesAt
  residueEquation subst_residueEquation agreement_of_equation half_precision_cleared_descent)
open RationalPolynomialPrimeIntegral (coefficients read subst_coefficients)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value
  value_of_representation value_multiply val_prime_power)
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal sum_floor)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuationOrder (val_congr atLeast_mono atLeast_congr_bound
  atLeast_zero_of_integral atLeast_multiply zle_refl zle_congr)
open RationalFiniteSum (sum subst_sum sum_at sum_well_formed)
open RationalFiniteFubini (row rowSumBody row_sum_at)
open GaussianRationalFubini (rowBody)
open private rationalBody term term_at from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private weighted_product_coord_summand_at from
  IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_up_shift_vec {r : ℕ} (σ : Fin n → PTm r) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) t) =
      Syn.subst (fun i => var i.succ) (Syn.subst σ t) := by
  change Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

/-! ## Prime-power valuation and factor cancellation for `atLeast` -/

/-- The canonical rational code of `p^k` is nonzero and has `p`-adic valuation `k`. -/
theorem value_nat_prime_power (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (natCode (pw p k)) ⋏ ZT.eq (value p (natCode (pw p k))) (ZT.ofNat k) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hpow : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le hp1 k
  have ha : Γ ⊢[PRAAx] le one (zabs (ZT.ofNat (pw p k))) :=
    le_congr (.eqRefl one) (zabs_ofNat _).eqSymm hpow
  have vr := value_of_representation p (natCode (pw p k)) one (ZT.ofNat (pw p k)) hp
    ha (le_refl one) (natCode_represents (pw p k))
  have vabs : Γ ⊢[PRAAx] val p (zabs (ZT.ofNat (pw p k))) ≐ k :=
    (val_congr (.eqRefl p) (zabs_ofNat _)).eqTrans (val_prime_power p k hp)
  have vone : Γ ⊢[PRAAx] val p one ≐ zero := val_one hp.andE₁
  have veq : Γ ⊢[PRAAx] ZT.eq (value p (natCode (pw p k))) (ZT.ofNat k) := by
    apply ZT.derive
    have e1 := ZT.toZ_eq vr.andE₂
    have e2 := natEq vabs
    have e3 := natEq vone
    rw [ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_zero, map_zero] at e1 e3 ⊢
    linear_combination e1 + e2 - e3
  exact .andI vr.andE₁ veq

/-- The canonical code of `p^k` has valuation at least `k`. -/
theorem atLeast_nat_prime_power (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (natCode (pw p k)) := by
  have h := value_nat_prime_power p k hp
  refine .impI (zle_congr (ZT.derive rfl) ?_ (zle_refl (ZT.ofNat k)))
  apply ZT.derive
  have e := ZT.toZ_eq (h.andE₂.wk : (nonzero (natCode (pw p k)) :: Γ) ⊢[PRAAx] _)
  linear_combination -e

/-- Multiplying by `p^k` shifts an `atLeast` lower bound upward by `k`. -/
theorem atLeast_mul_prime_power (p k x : PTm n) (j : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p j x) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k + j) (multiply (natCode (pw p k)) x) :=
  atLeast_multiply hp (atLeast_nat_prime_power p k hp) hx

/-- Cancelling a leading factor `p^k` subtracts `k` from a proved valuation bound. -/
theorem atLeast_drop_prime_power (p k x : PTm n) (j : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] atLeast p (ZT.ofNat k + j) (multiply (natCode (pw p k)) x)) :
    Γ ⊢[PRAAx] atLeast p j x := by
  unfold atLeast
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have hx : Δ ⊢[PRAAx] nonzero x := Prf.hyp0
  have hpw := value_nat_prime_power p k (hp.wk : Δ ⊢[PRAAx] prime p)
  have vm := value_multiply p (natCode (pw p k)) x hp.wk hpw.andE₁ hx
  have hz : Δ ⊢[PRAAx] zle (ZT.ofNat k + j) (value p (multiply (natCode (pw p k)) x)) :=
    h.wk.impE vm.andE₁
  ipra_zle zsl hz with -ZT.toZ_eq vm.andE₂ - ZT.toZ_eq hpw.andE₂

/-- Cancellation equivalence for multiplication by `p^k`. -/
theorem atLeast_mul_prime_power_iff (p k x : PTm n) (j : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (atLeast p (ZT.ofNat k + j) (multiply (natCode (pw p k)) x)) (atLeast p j x) :=
  .andI (.impI (atLeast_drop_prime_power p k x j hp.wk Prf.hyp0))
    (.impI (atLeast_mul_prime_power p k x j hp.wk Prf.hyp0))

/-- Cancelling a single factor of `p` loses at most one unit of valuation (`k ↦ k - 1`). -/
theorem atLeast_drop_prime (p x : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] atLeast p k (multiply (natCode p) x)) :
    Γ ⊢[PRAAx] atLeast p (k - ZT.ofNat one) x := by
  have heq : Γ ⊢[PRAAx] multiply (natCode (pw p one)) x ≐ multiply (natCode p) x :=
    multiply_congr (natCode_congr (pw_one p)) (.eqRefl x)
  have hk : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one + (k - ZT.ofNat one)) k := by
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_sub]
    ring
  have hm := floor_of_equal p _ _ k hp (rationalEq_of_eq heq) h
  exact atLeast_drop_prime_power p one x (k - ZT.ofNat one) hp (atLeast_congr_bound hk hm)

/-- Natural-floor single-prime cancellation: `v_p(p x) ≥ j + 1 ⊢ v_p(x) ≥ j`. -/
theorem atLeast_drop_prime_succ (p x j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] atLeast p (ZT.ofNat (succ j)) (multiply (natCode p) x)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat j) x := by
  have hk : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat j) (ZT.ofNat (succ j) - ZT.ofNat one) := by
    apply ZT.derive
    have hone : (one : PTm n) = succ zero := rfl
    rw [hone]
    simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
    ring
  exact atLeast_congr_bound hk (atLeast_drop_prime p x (ZT.ofNat (succ j)) hp h)

/-! ## Uniform vector valuation lower bounds -/

/-- Every entry `V_i` for `i < m` has `p`-adic valuation at least `k`. -/
def vectorAtLeast (p : PTm n) (k : ZT n) (m V : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    atLeast (Syn.shift p) ⟨Syn.shift k.pos, Syn.shift k.neg⟩ (entry (Syn.shift V) (var 0)))

theorem subst_vectorAtLeast {r : ℕ} (σ : Fin n → PTm r) (p : PTm n) (k : ZT n) (m V : PTm n) :
    (vectorAtLeast p k m V).subst σ =
      vectorAtLeast (Syn.subst σ p) (k.subst σ) (Syn.subst σ m) (Syn.subst σ V) := by
  simp only [vectorAtLeast, Fm.subst_all, Fm.subst_imp, subst_lt, subst_atLeast, subst_entry,
    Syn.subst_var, ZT.subst, Syn.up_zero, Syn.shift, subst_up_shift_vec]

/-- Read `vectorAtLeast p k m V` at any coordinate `i < m`. -/
theorem vector_atLeast_at (p : PTm n) (k : ZT n) (m V i : PTm n)
    (h : Γ ⊢[PRAAx] vectorAtLeast p k m V) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] atLeast p k (entry V i) := by
  have hi' := h.allE i
  simp only [Fm.subst_imp, subst_lt, Syn.inst_zero, Syn.subst_inst_shift,
    subst_atLeast, subst_entry, ZT.subst, Syn.subst_var] at hi'
  exact hi'.impE hi

/-- Shift-invariance of integer lower bounds in `vectorAtLeast`. -/
theorem vector_atLeast_congr_bound {p m V : PTm n} {k l : ZT n}
    (hkl : Γ ⊢[PRAAx] ZT.eq k l) (hv : Γ ⊢[PRAAx] vectorAtLeast p l m V) :
    Γ ⊢[PRAAx] vectorAtLeast p k m V := by
  unfold vectorAtLeast
  ipra_enter [hi] with [hv, hkl] using [subst_vectorAtLeast, subst_atLeast, subst_entry, ZT.subst_eq]
  have h1 := vector_atLeast_at (Syn.shift p) (l.subst fun t => var t.succ) (Syn.shift m)
    (Syn.shift V) (var 0) hv hi
  exact atLeast_congr_bound hkl h1

/-- Every `p`-integral coordinate vector satisfies `vectorAtLeast p 0 m V`. -/
theorem vector_atLeast_zero_of_coefficients (p m V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] coefficients p V m) :
    Γ ⊢[PRAAx] vectorAtLeast p (ZT.ofNat zero) m V := by
  unfold vectorAtLeast
  ipra_enter [hl] with [hp, hv] using [subst_prime, subst_coefficients, subst_atLeast, subst_entry]
  exact atLeast_zero_of_integral hp (read _ _ _ _ hv hl)

/-- Entrywise `wellFormed` vector with `vectorAtLeast p 0 m V` is `p`-integral. -/
theorem coefficients_of_vector_atLeast_zero (p m V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      RationalNormalForm.wellFormed (entry (Syn.shift V) (var 0))))
    (hv : Γ ⊢[PRAAx] vectorAtLeast p (ZT.ofNat zero) m V) :
    Γ ⊢[PRAAx] coefficients p V m := by
  unfold coefficients
  ipra_enter [hl] with [hp, hv] using [subst_prime, subst_vectorAtLeast, subst_integral, subst_entry]
  have hw0 := hw.allOpen.wk.impE hl
  exact integral_of_nonnegative (Syn.shift p) (entry (Syn.shift V) (var 0)) hp hw0
    (vector_atLeast_at (Syn.shift p) (ZT.ofNat zero) (Syn.shift m) (Syn.shift V) (var 0) hv hl)

/-- `rationalProduct T m X Y` with `vectorAtLeast p 0` is unconditionally `p`-integral
(entries are finite sums and therefore automatically `wellFormed`). -/
theorem product_coefficients_of_vector_atLeast_zero (p T m X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hxy : Γ ⊢[PRAAx] vectorAtLeast p (ZT.ofNat zero) m (rationalProduct T m X Y)) :
    Γ ⊢[PRAAx] coefficients p (rationalProduct T m X Y) m := by
  unfold coefficients
  ipra_enter [hl] with [hp, hxy] using [subst_prime, subst_vectorAtLeast, subst_integral,
    subst_entry, subst_rationalProduct]
  have eqCoord := rational_product_at (Syn.shift T) (Syn.shift m) (Syn.shift X) (Syn.shift Y)
    (var 0) hl
  have hAt := vector_atLeast_at (Syn.shift p) (ZT.ofNat zero) (Syn.shift m)
    (rationalProduct (Syn.shift T) (Syn.shift m) (Syn.shift X) (Syn.shift Y)) (var 0) hxy hl
  have hCoordAt := floor_of_equal (Syn.shift p) _ _ (ZT.ofNat zero) hp
    (rationalEq_of_eq eqCoord.eqSymm) hAt
  have hCoordInt := integral_of_nonnegative (Syn.shift p) _ hp (sum_well_formed _ _ _) hCoordAt
  exact integral_congr _ eqCoord hCoordInt

/-- Congruence along coordinatewise equality for `vectorAtLeast`. -/
theorem vector_atLeast_congr (p m V W : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift V) (var 0) ≐ entry (Syn.shift W) (var 0)))
    (hw : Γ ⊢[PRAAx] vectorAtLeast p k m W) :
    Γ ⊢[PRAAx] vectorAtLeast p k m V := by
  unfold vectorAtLeast
  ipra_enter [hl] with [hp, hw] using [subst_prime, subst_vectorAtLeast, subst_atLeast, subst_entry]
  have hveq := heq.allOpen.wk.impE hl
  have hwk := vector_atLeast_at (Syn.shift p) (k.subst fun i => var i.succ) (Syn.shift m)
    (Syn.shift W) (var 0) hw hl
  exact floor_of_equal (Syn.shift p) _ _ _ hp (rationalEq_of_eq hveq) hwk

private theorem term_at_rowBody (T X Y i j l : PTm n) :
    Γ ⊢[PRAAx] inst3 rationalBody (fstT (pairT i (data T X Y l))) j (sndT (pairT i (data T X Y l))) ≐
      multiply (multiply (entry X i) (entry Y j)) (natCode (basisProductEntry T i j l)) := by
  simpa only [term] using term_at (Γ := Γ) T X Y i j l

/-! ## Valuation preservation under left multiplication by an integral vector -/

/-- Multiplying a vector of valuation `≥ k` on the left by any `p`-integral
vector preserves valuation `≥ k` in a table `T` with natural structure constants. -/
theorem vector_product_atLeast (p T m X Y : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] coefficients p X m) (hy : Γ ⊢[PRAAx] vectorAtLeast p k m Y) :
    Γ ⊢[PRAAx] vectorAtLeast p k m (rationalProduct T m X Y) := by
  unfold vectorAtLeast
  ipra_enter [hl] with [hp, hx, hy] using [subst_prime, subst_coefficients, subst_vectorAtLeast,
    subst_atLeast, subst_entry, subst_rationalProduct]
  have eqProd := rational_product_at (Syn.shift T) (Syn.shift m) (Syn.shift X) (Syn.shift Y)
    (var 0) hl
  refine floor_of_equal (Syn.shift p) _ _ _ hp (rationalEq_of_eq eqProd) ?_
  unfold rationalCoordinate RationalFiniteFubini.rowFirst
  refine sum_floor _ (Syn.shift p) (Syn.shift m)
    (pairT (Syn.shift m) (data (Syn.shift T) (Syn.shift X) (Syn.shift Y) (var 0)))
    (k.subst fun t => var t.succ) hp ?_
  ipra_enter [hi] with [hp, hx, hy] using [subst_prime, subst_coefficients, subst_vectorAtLeast,
    subst_atLeast, subst_pairT, subst_data]
  refine floor_of_equal (Syn.shift (Syn.shift p)) _ _ _ hp
    (rationalEq_of_eq (row_sum_at rationalBody (var 0) _ _)) ?_
  unfold RationalFiniteFubini.row
  refine sum_floor _ (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift m))
    (pairT (var 0) (data (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift X))
      (Syn.shift (Syn.shift Y)) (var 1)))
    (ZT.subst (fun i => var i.succ) (ZT.subst (fun i => var i.succ) k)) hp ?_
  ipra_enter [hj] with [hp, hx, hy, hi] using [subst_prime, subst_coefficients,
    subst_vectorAtLeast, subst_atLeast, subst_pairT, subst_data]
  refine floor_of_equal (Syn.shift (Syn.shift (Syn.shift p))) _ _ _ hp
    (rationalEq_of_eq (term_at_rowBody _ _ _ (var 1) (var 0) (var 2))) ?_
  have hx0 : _ ⊢[PRAAx] atLeast (Syn.shift (Syn.shift (Syn.shift p))) (ZT.ofNat zero)
      (entry (Syn.shift (Syn.shift (Syn.shift X))) (var 1)) :=
    atLeast_zero_of_integral hp (read _ _ _ _ hx hi)
  have hy0 := vector_atLeast_at _ _ _ _ (var 0) hy hj
  have hb0 : _ ⊢[PRAAx] atLeast (Syn.shift (Syn.shift (Syn.shift p))) (ZT.ofNat zero)
      (natCode (basisProductEntry (Syn.shift (Syn.shift (Syn.shift T))) (var 1) (var 0) (var 2))) :=
    atLeast_zero_of_integral hp (nat_integral _ _ hp)
  have hmul := atLeast_multiply hp (atLeast_multiply hp hx0 hy0) hb0
  refine atLeast_congr_bound ?_ hmul
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  simp only [ZT.toZ]
  ring

/-! ## Descent by `X^{D-1}` and `X V` (`rh_carry.tex` §2.2) -/

/-- One-extra-power descent (`X^D = p U`, `U V = 1` modeled abstractly on the
free finite algebra `T`): if `B` is `p`-integral (modeling `X V`),
`B · (A · V) = p · V` coordinatewise, and `v_p(A · V) ≥ k` in every coordinate,
then `v_p(V) ≥ k - 1` in every coordinate. -/
theorem vector_valuation_descent (p T m A B V : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] coefficients p B m)
    (hrel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (rationalProduct T m B (rationalProduct T m A V))) (var 0) ≐
        multiply (natCode (Syn.shift p)) (entry (Syn.shift V) (var 0))))
    (hAV : Γ ⊢[PRAAx] vectorAtLeast p k m (rationalProduct T m A V)) :
    Γ ⊢[PRAAx] vectorAtLeast p (k - ZT.ofNat one) m V := by
  have hBAV := vector_product_atLeast p T m B (rationalProduct T m A V) k hp hB hAV
  unfold vectorAtLeast
  ipra_enter [hl] with [hp, hBAV] using [subst_prime, subst_vectorAtLeast,
    subst_atLeast, subst_entry, subst_natCode, subst_multiply, subst_rationalProduct]
  have hr := hrel.allOpen.wk.impE hl
  simp only [Syn.shift, subst_rationalProduct] at hr
  have hAt := vector_atLeast_at (Syn.shift p) (k.subst fun t => var t.succ) (Syn.shift m)
    (rationalProduct (Syn.shift T) (Syn.shift m) (Syn.shift B)
      (rationalProduct (Syn.shift T) (Syn.shift m) (Syn.shift A) (Syn.shift V))) (var 0) hBAV hl
  exact atLeast_drop_prime _ _ _ hp
    (floor_of_equal (Syn.shift p) _ _ _ hp (rationalEq_of_eq hr.eqSymm) hAt)

/-- Natural-exponent specialization of `vector_valuation_descent`:
`v_p(A · V) ≥ j + 1 ⊢ v_p(V) ≥ j`. -/
theorem vector_valuation_descent_succ (p T m A B V j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] coefficients p B m)
    (hrel : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (rationalProduct T m B (rationalProduct T m A V))) (var 0) ≐
        multiply (natCode (Syn.shift p)) (entry (Syn.shift V) (var 0))))
    (hAV : Γ ⊢[PRAAx] vectorAtLeast p (ZT.ofNat (succ j)) m (rationalProduct T m A V)) :
    Γ ⊢[PRAAx] vectorAtLeast p (ZT.ofNat j) m V := by
  have h := vector_valuation_descent p T m A B V (ZT.ofNat (succ j)) hp hB hrel hAV
  have keq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat j) (ZT.ofNat (succ j) - ZT.ofNat one) := by
    apply ZT.derive
    have hone : (one : PTm n) = succ zero := rfl
    rw [hone]
    simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
    ring
  exact vector_atLeast_congr_bound keq h

/-! ## Finite linear-combination intertwining descent -/

/-- If every weighted coordinate summand `c(i, x) * (T · A · G(i, x))_l` has
valuation `≥ k`, then `A · ∑_{i<N} c(i, x) G(i, x)` has valuation `≥ k` in every
coordinate `l < m`. -/
theorem linear_combination_vector_descent (p : PTm n) (c G : PTm 2) (T m A N x : PTm n)
    (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hcoords : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift k.pos), Syn.shift (Syn.shift k.neg)⟩
          (multiply (inst2 c (var 0) (Syn.shift (Syn.shift x)))
            (rationalCoordinate (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m))
              (Syn.shift (Syn.shift A)) (inst2 G (var 0) (Syn.shift (Syn.shift x))) (var 1)))))) :
    Γ ⊢[PRAAx] vectorAtLeast p k m
      (rationalProduct T m A (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x))) := by
  unfold vectorAtLeast
  ipra_enter [hl] with [hp] using [subst_prime, subst_atLeast, subst_entry,
    subst_rationalProduct, subst_rationalVectorSum, subst_pairT]
  have eqProd := rational_product_linear_comb_at c G (Syn.shift T) (Syn.shift m) (Syn.shift A)
    (Syn.shift N) (Syn.shift x) (var 0) hl
  refine floor_of_equal (Syn.shift p) _ _ _ hp (rationalEq_of_eq eqProd) ?_
  refine sum_floor (weightedProductCoordSummand c G) (Syn.shift p) (Syn.shift N)
    (productCoordData (Syn.shift T) (Syn.shift m) (Syn.shift A) (var 0) (Syn.shift x))
    ⟨Syn.shift k.pos, Syn.shift k.neg⟩ hp ?_
  have hinner : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift k.pos), Syn.shift (Syn.shift k.neg)⟩
          (multiply (inst2 c (var 0) (Syn.shift (Syn.shift x)))
            (rationalCoordinate (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m))
              (Syn.shift (Syn.shift A)) (inst2 G (var 0) (Syn.shift (Syn.shift x))) (var 1)))) :=
    hcoords.allOpen.wk.impE hl
  ipra_enter [hi] with [hp] using [subst_prime, subst_atLeast, subst_productCoordData,
    subst_inst2, subst_rationalCoordinate]
  refine floor_of_equal (Syn.shift (Syn.shift p)) _ _ _ hp
    (rationalEq_of_eq (weighted_product_coord_summand_at c G
      (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift A))
      (var 1) (Syn.shift (Syn.shift x)) (var 0))) ?_
  have hstep : (lt (var 0) (Syn.shift (Syn.shift N)) ::
      lt (var 1) (Syn.shift (Syn.shift m)) :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift k.pos), Syn.shift (Syn.shift k.neg)⟩
          (multiply (inst2 c (var 0) (Syn.shift (Syn.shift x)))
            (rationalCoordinate (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift m))
              (Syn.shift (Syn.shift A)) (inst2 G (var 0) (Syn.shift (Syn.shift x))) (var 1))) := by
    simpa only [List.map_cons, List.map_map, Fm.shift, Syn.shift, subst_lt, Syn.subst_var,
      Fin.succ_zero_eq_one] using
      (hinner.allOpen.wk : (lt (var 0) (Syn.shift (Syn.shift N)) ::
        (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] _)
  exact hstep.impE hi

/-! ## Lossless integral dot factorization (`rh_carry.tex` L61) -/

private def rationalDotBody : PTm 2 :=
  multiply (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

/-- Standard dot product of the first `m` coordinates of `X` and `V`. -/
def rationalDot (m X V : PTm n) : PTm n :=
  sum rationalDotBody m (pairT X V)

ipra_subst rationalDot [subst_sum, subst_pairT]

theorem rational_dot_at (X V i : PTm n) :
    Γ ⊢[PRAAx] inst2 rationalDotBody i (pairT X V) ≐ multiply (entry X i) (entry V i) := by
  have hx := fst_pair (Γ := Γ) X V
  have hv := snd_pair (Γ := Γ) X V
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT X V] rationalDotBody ≐ _
  simp only [rationalDotBody, subst_multiply, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact multiply_congr (entry_congr hx (.eqRefl i)) (entry_congr hv (.eqRefl i))

/-- If the final scalar output factors through a vector `V` with `v_p(V) ≥ k`
via a `p`-integral linear functional `X`, then the scalar output has
valuation `≥ k` with zero valuation loss (`rh_carry.tex` L61). -/
theorem lossless_factor_valuation (p m X V : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] coefficients p X m) (hv : Γ ⊢[PRAAx] vectorAtLeast p k m V) :
    Γ ⊢[PRAAx] atLeast p k (rationalDot m X V) := by
  unfold rationalDot
  refine sum_floor rationalDotBody p m (pairT X V) k hp ?_
  ipra_enter [hi] with [hp, hx, hv] using [subst_prime, subst_coefficients,
    subst_vectorAtLeast, subst_atLeast, subst_pairT]
  refine floor_of_equal (Syn.shift p) _ _ _ hp
    (rationalEq_of_eq (rational_dot_at (Syn.shift X) (Syn.shift V) (var 0))) ?_
  have hx0 := atLeast_zero_of_integral hp (read _ _ _ _ hx hi)
  have hv0 := vector_atLeast_at (Syn.shift p) (k.subst fun t => var t.succ)
    (Syn.shift m) (Syn.shift V) (var 0) hv hi
  have keq : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      ZT.eq ⟨(ZT.subst (fun t => var t.succ) k).pos, (ZT.subst (fun t => var t.succ) k).neg⟩
        (ZT.ofNat zero + ZT.subst (fun t => var t.succ) k) := by
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    simp only [ZT.toZ]
    ring
  exact atLeast_congr_bound keq (atLeast_multiply hp hx0 hv0)

/-! ## Coordinatewise half-precision cleared vector twist descent (`2d → d`) -/

/-- If `p^{2d} G` agrees coordinatewise modulo `p^{2d}` with natural words `Z`
satisfying `Z_l ≡ p^d W_l (mod p^{2d})`, then `p^d G` is `p`-integral on every
coordinate `l < m` and satisfies `p^d G_l ≡ W_l (mod p^d)`. -/
theorem cleared_vector_twist_descent (p d m G Z W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] clearedTable p (d + d) (pw p (d + d)) m G Z)
    (hrem : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (entry (Syn.shift Z) (var 0)) (pw (Syn.shift p) (Syn.shift d + Syn.shift d)) ≐
        rem (pw (Syn.shift p) (Syn.shift d) * entry (Syn.shift W) (var 0))
          (pw (Syn.shift p) (Syn.shift d + Syn.shift d)))) :
    Γ ⊢[PRAAx] coefficients p (rationalScale m (natCode (pw p d)) G) m ⋏
      clearedTable p d (pw p d) m G W := by
  refine .andI ?_ ?_
  · unfold coefficients
    ipra_enter [hl] with [hp, hg] using [subst_prime, subst_clearedTable,
      subst_integral, subst_entry, subst_rationalScale, subst_natCode]
    have e := cleared_table_at _ _ _ _ _ _ _ hg hl
    have r := hrem.allOpen.wk.impE hl
    have hdesc := half_precision_cleared_descent (Syn.shift p) (Syn.shift d)
      (entry (Syn.shift G) (var 0)) (entry (Syn.shift Z) (var 0)) (entry (Syn.shift W) (var 0))
      hp e r
    have hscale := rational_scale_at (Syn.shift m) (natCode (pw (Syn.shift p) (Syn.shift d)))
      (Syn.shift G) (var 0) hl
    exact integral_congr _ hscale hdesc.andE₁
  · unfold clearedTable
    ipra_enter [hl] with [hp, hg] using [subst_prime, subst_clearedTable,
      subst_agreesAt, subst_multiply, subst_natCode, subst_entry]
    have e := cleared_table_at _ _ _ _ _ _ _ hg hl
    have r := hrem.allOpen.wk.impE hl
    have hdesc := half_precision_cleared_descent (Syn.shift p) (Syn.shift d)
      (entry (Syn.shift G) (var 0)) (entry (Syn.shift Z) (var 0)) (entry (Syn.shift W) (var 0))
      hp e r
    exact agreement_of_equation hp hdesc

#print axioms value_nat_prime_power
#print axioms atLeast_nat_prime_power
#print axioms atLeast_mul_prime_power
#print axioms atLeast_drop_prime_power
#print axioms atLeast_mul_prime_power_iff
#print axioms atLeast_drop_prime
#print axioms atLeast_drop_prime_succ
#print axioms vector_atLeast_at
#print axioms vector_atLeast_congr_bound
#print axioms vector_atLeast_zero_of_coefficients
#print axioms coefficients_of_vector_atLeast_zero
#print axioms product_coefficients_of_vector_atLeast_zero
#print axioms vector_atLeast_congr
#print axioms vector_product_atLeast
#print axioms vector_valuation_descent
#print axioms vector_valuation_descent_succ
#print axioms linear_combination_vector_descent
#print axioms rational_dot_at
#print axioms lossless_factor_valuation
#print axioms cleared_vector_twist_descent

end LeanProofs.IPRA.Algebra.FiniteAlgebra
