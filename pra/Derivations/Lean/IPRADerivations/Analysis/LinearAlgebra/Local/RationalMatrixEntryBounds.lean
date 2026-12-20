import IPRADerivations.Core.IntegerBounds
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion

/-! # Entrywise valuation bounds for rectangular rational matrices

For a nonzero scalar `d`, a well-formed matrix `W` is integral at `p` exactly
when each entry of `d W` has valuation at least `v_p(d)`. This lets inverse
and projector tests use the same criterion without expanding both quantifiers.

The namespace retains the original names of the projector test formulas.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectorDenominatorTest

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_commutative)
open RationalDivision (reciprocal subst_reciprocal rationalEq_of_eq rationalEq_refl
  rationalEq_symm rationalEq_trans)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at matEq_scaleMat_reciprocal
  scaleMat_congr_matEq wellFormedRect_scaleMat scaleMat_comm)
open RationalMatrixAlgebra (matEq matEq_at matEq_symm matEq_refl matEq_trans subst_matEq
  wellFormedRect subst_wellFormedRect wellFormedRect_at integralRect integralRectRow
  subst_integralRect integralRect_at integral_of_rationalEq)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio value_ratio)
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder (zle_refl atLeast_zero_of_integral atLeast_multiply
  atLeast_congr_bound atLeast_mono integral_divide_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Variable shift on signed integers `ZT`. -/
def ztShift {m : ℕ} (z : ZT m) : ZT (m + 1) :=
  ⟨Syn.shift z.pos, Syn.shift z.neg⟩

theorem subst_ztShift {k l : ℕ} (σ : Fin k → PTm l) (z : ZT k) :
    (ztShift z).subst (Syn.up σ) = ztShift (z.subst σ) := by
  simp only [ztShift, ZT.subst, RationalMatrixAlgebra.subst_up_shift]

theorem inst_ztShift {k : ℕ} (a : PTm k) (z : ZT k) :
    (ztShift z).subst (Syn.inst a) = z :=
  InductTactics.ztShift_subst_inst z a

theorem ztShift_value {k : ℕ} (p x : PTm k) :
    ztShift (value p x) = value (Syn.shift p) (Syn.shift x) :=
  subst_value (fun i => var i.succ) p x

theorem ztShift_ofNat {k : ℕ} (a : PTm k) :
    ztShift (ZT.ofNat a) = ZT.ofNat (Syn.shift a) := by
  simp only [ztShift, ZT.ofNat, Syn.shift, ConciseIPRA.PTm.subst_zero]

/-- Universal matrix entrywise `p`-adic valuation bound formula
`∀ i < P, ∀ j < Q, atLeast p s (cell B i j)`. -/
def matEntryAtLeast (p : PTm n) (s : ZT n) (B P Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift P) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      atLeast (Syn.shift (Syn.shift p))
        (ztShift (ztShift s))
        (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))))

theorem subst_matEntryAtLeast {l : ℕ} (σ : Fin n → PTm l)
    (p : PTm n) (s : ZT n) (B P Q : PTm n) :
    (matEntryAtLeast p s B P Q).subst σ =
      matEntryAtLeast (Syn.subst σ p) (ZT.subst σ s)
        (Syn.subst σ B) (Syn.subst σ P) (Syn.subst σ Q) := by
  simp only [matEntryAtLeast, Fm.subst_all, Fm.subst_imp, subst_lt, subst_atLeast,
    subst_cell, subst_ztShift, Syn.subst_var, Syn.up_one, Syn.up_zero,
    RationalMatrixAlgebra.subst_up_shift]
  rfl

theorem matEntryAtLeast_intro (p : PTm n) (s : ZT n) (B P Q : PTm n)
    (h : (lt (var 0) (Syn.shift (Syn.shift Q)) :: lt (var 1) (Syn.shift (Syn.shift P)) ::
      (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx]
      atLeast (Syn.shift (Syn.shift p)) (ztShift (ztShift s))
        (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] matEntryAtLeast p s B P Q := by
  unfold matEntryAtLeast
  ipra_enter [hi, hj] using [subst_atLeast, subst_cell]
  simpa only [List.map_map, Syn.shift] using h

theorem matEntryAtLeast_elim {p : PTm n} {s : ZT n} {B P Q i j : PTm n}
    (h : Γ ⊢[PRAAx] matEntryAtLeast p s B P Q)
    (hi : Γ ⊢[PRAAx] lt i P) (hj : Γ ⊢[PRAAx] lt j Q) :
    Γ ⊢[PRAAx] atLeast p s (cell B i j) := by
  have row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift Q) ⟶
      atLeast (Syn.shift p) (ztShift s) (cell (Syn.shift B) (Syn.shift i) (var 0))) := by
    ipra_elim h at i with [hi] using [matEntryAtLeast, subst_atLeast, subst_cell,
      subst_ztShift, inst_ztShift, RationalMatrixAlgebra.subst_up_shift]
  ipra_elim row at j with [hj] using [subst_atLeast, subst_cell, inst_ztShift]

/-- A weaker lower bound holds on every entry. -/
theorem matEntryAtLeast_mono {p : PTm n} {s t : ZT n} {A P Q : PTm n}
    (hst : Γ ⊢[PRAAx] zle s t) (hA : Γ ⊢[PRAAx] matEntryAtLeast p t A P Q) :
    Γ ⊢[PRAAx] matEntryAtLeast p s A P Q := by
  unfold matEntryAtLeast
  ipra_enter [hi, hj] with [hst, hA] using
    [ZT.subst_zle, subst_matEntryAtLeast, subst_atLeast, subst_cell]
  exact atLeast_mono hst (matEntryAtLeast_elim hA hi hj)

theorem matEntryAtLeast_congr_matEq_bound {p : PTm n} {s t : ZT n} {A B P Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hst : Γ ⊢[PRAAx] ZT.eq s t)
    (hAB : Γ ⊢[PRAAx] matEq A B P Q)
    (hA : Γ ⊢[PRAAx] matEntryAtLeast p s A P Q) :
    Γ ⊢[PRAAx] matEntryAtLeast p t B P Q := by
  unfold matEntryAtLeast
  ipra_enter [hi, hj] with [hp, hst, hAB, hA] using [subst_prime, ZT.subst_eq,
    subst_matEq, subst_matEntryAtLeast, subst_atLeast, subst_cell]
  exact atLeast_congr_bound (ZT.eq_symm hst) (floor_of_equal _ _ _ _ hp
    (rationalEq_symm (matEq_at hAB hi hj)) (matEntryAtLeast_elim hA hi hj))

/-- Multiplication by `d` adds at least its valuation to an integral entry. -/
theorem matEntryAtLeast_of_integralRect {p d W A P Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] matEq A (scaleMat d W P Q) P Q)
    (hw : Γ ⊢[PRAAx] integralRect p W P Q) :
    Γ ⊢[PRAAx] matEntryAtLeast p (value p d) A P Q := by
  unfold matEntryAtLeast
  ipra_enter [hi, hj] with [hp, hA, hw] using [subst_prime, subst_matEq, subst_scaleMat,
    subst_integralRect, subst_atLeast, subst_cell, ztShift_value, subst_value]
  ipra_scope [_, _] _ Δ shifting [p, d]
  have hd : Δ ⊢[PRAAx] atLeast p' (value p' d') d' := .impI (zle_refl _)
  have hw0 := atLeast_zero_of_integral hp (integralRect_at hw hi hj)
  refine floor_of_equal _ _ _ _ hp (rationalEq_trans (matEq_at hA hi hj)
    (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi hj))) ?_
  refine atLeast_congr_bound ?_ (atLeast_multiply hp hd hw0)
  refine ZT.derive ?_
  simp only [ZT.toZ_add, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.add_zero]
  rfl

/-- Divide entrywise by a nonzero scalar whose valuation is a lower bound. -/
theorem integralRect_of_matEntryAtLeast {p d W A P Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] nonzero d)
    (hw : Γ ⊢[PRAAx] wellFormedRect W P Q)
    (heq : Γ ⊢[PRAAx] matEq W (scaleMat (reciprocal d) A P Q) P Q)
    (ha : Γ ⊢[PRAAx] matEntryAtLeast p (value p d) A P Q) :
    Γ ⊢[PRAAx] integralRect p W P Q := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hd, hw, heq, ha] using [subst_prime, subst_nonzero,
    subst_wellFormedRect, subst_matEq, subst_scaleMat, subst_reciprocal,
    subst_matEntryAtLeast, subst_value, subst_integral, subst_cell]
  refine integral_of_rationalEq hp (wellFormedRect_at hw hi hj) ?_
    (integral_divide_of_le hp hd (matEntryAtLeast_elim ha hi hj))
  exact rationalEq_trans (matEq_at heq hi hj)
    (rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_commutative _ _)))

/-- A common denominator turns integrality into a bound on the numerator matrix. -/
theorem integralRect_iff_matEntryAtLeast {p d W A P Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] nonzero d)
    (hw : Γ ⊢[PRAAx] wellFormedRect W P Q)
    (hA : Γ ⊢[PRAAx] matEq A (scaleMat d W P Q) P Q) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p W P Q) (matEntryAtLeast p (value p d) A P Q) := by
  have heq := matEq_scaleMat_reciprocal hd (matEq_symm hA)
  exact .andI (.impI (matEntryAtLeast_of_integralRect hp.wk hA.wk Prf.hyp0))
    (.impI (integralRect_of_matEntryAtLeast hp.wk hd.wk hw.wk heq.wk Prf.hyp0))

/-- Replacing both the matrix and the valuation bound by equal ones preserves the test. -/
theorem matEntryAtLeast_iff_of_congr {p : PTm n} {s t : ZT n} {A B P Q : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hst : Γ ⊢[PRAAx] ZT.eq s t) (hAB : Γ ⊢[PRAAx] matEq A B P Q) :
    Γ ⊢[PRAAx] Fm.iff (matEntryAtLeast p s A P Q) (matEntryAtLeast p t B P Q) :=
  .andI (.impI (matEntryAtLeast_congr_matEq_bound hp.wk hst.wk hAB.wk Prf.hyp0))
    (.impI (matEntryAtLeast_congr_matEq_bound hp.wk (ZT.eq_symm hst.wk) (matEq_symm hAB.wk) Prf.hyp0))

/-- Multiplying an integral matrix by `p^a` gives an entrywise valuation bound of `a`. -/
theorem matEntryAtLeast_ratio_scaleMat_of_integral {p A P Q : PTm n} (a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A P Q) :
    Γ ⊢[PRAAx] matEntryAtLeast p (ZT.ofNat a) (scaleMat (ratio p a zero) A P Q) P Q := by
  have h := matEntryAtLeast_of_integralRect (d := ratio p a zero) hp (matEq_refl _ _ _) hA
  exact matEntryAtLeast_congr_matEq_bound hp (value_ratio p a zero hp).andE₂ (matEq_refl _ _ _) h

/-- The same numerator and denominator criterion applies after any common scaling. -/
theorem integralRect_scaleMat_iff_matEntryAtLeast {p d W A P Q : PTm n} (s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] nonzero d)
    (hA : Γ ⊢[PRAAx] matEq A (scaleMat d W P Q) P Q) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p (scaleMat s W P Q) P Q)
      (matEntryAtLeast p (value p d) (scaleMat s A P Q) P Q) := by
  refine integralRect_iff_matEntryAtLeast hp hd (wellFormedRect_scaleMat _ _ _ _) ?_
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hA) ?_
  exact scaleMat_comm _ _ _ _ _

#print axioms matEntryAtLeast_iff_of_congr
#print axioms matEntryAtLeast_ratio_scaleMat_of_integral
#print axioms integralRect_scaleMat_iff_matEntryAtLeast
#print axioms matEntryAtLeast_mono
#print axioms matEntryAtLeast_congr_matEq_bound
#print axioms integralRect_iff_matEntryAtLeast

end LeanProofs.IPRA.Analysis.RationalProjectorDenominatorTest
