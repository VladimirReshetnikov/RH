import IPRADerivations.Foundations.StandardModel.FiniteRadix
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Read the marked coefficients after the Kronecker substitution

A common radix greater than every digit of every supported exponent
preserves the coefficients and the independence of the marked
polynomials. This is the standard-model coefficient comparison for
the numerical exponents used by TerminalFillingKronecker. Only the
digit bounds are needed, even when the radix is zero or one.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedKronecker

open LeanProofs.IPRA.Foundations.RadixWords (digits_sum ofFn_digits)
open scoped BigOperators

/-- The additive map on monomial exponents used for the substitution. -/
def exponent {N : ℕ} (b : ℕ) : (Fin N →₀ ℕ) →+ ℕ where
  toFun d := ∑ i : Fin N, d i * b ^ (i : ℕ)
  map_zero' := by simp
  map_add' a c := by simp [add_mul, Finset.sum_add_distrib]

/-- A bounded exponent vector can be read back from its Kronecker exponent. -/
theorem exponent_digits {N b : ℕ} {d : Fin N →₀ ℕ} (hd : ∀ i, d i < b) :
    exponent b d < b ^ N ∧ ∀ i : Fin N, exponent b d / b ^ i.val % b = d i := by
  simpa only [digits_sum, exponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
    ofFn_digits (b := b) d hd

theorem exponent_injOn {N b : ℕ} :
    Set.InjOn (exponent (N := N) b) {d | ∀ i : Fin N, d i < b} := by
  intro a ha c hc h
  ext i
  rw [← (exponent_digits (b := b) (d := a) ha).2 i, h, (exponent_digits (b := b) (d := c) hc).2 i]

/-- Send a variable with index i to the univariate power X^(b^i). -/
noncomputable def specialize {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ) :
    MvPolynomial (Fin N) R →+* Polynomial R :=
  AddMonoidAlgebra.mapDomainRingHom R (exponent b)

/-- Every supported exponent of the polynomial has digits below b. -/
def digitsBound {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ)
    (P : MvPolynomial (Fin N) R) : Prop :=
  ∀ d ∈ P.support, ∀ i : Fin N, d i < b

theorem coeff_specialize {R : Type*} [CommSemiring R] {N b : ℕ}
    {P : MvPolynomial (Fin N) R} (hP : digitsBound b P)
    {d : Fin N →₀ ℕ} (hd : ∀ i : Fin N, d i < b) :
    (specialize b P).coeff (exponent b d) = P.coeff d := by
  exact Finsupp.mapDomain_apply' {a : Fin N →₀ ℕ | ∀ i : Fin N, a i < b} (AddMonoidAlgebra.coeff P)
    (fun _ ha => hP _ ha) exponent_injOn hd

/-- Two bounded polynomials with the same specialization have the same original coefficients. -/
theorem specialize_injOn {R : Type*} [CommSemiring R] {N b : ℕ} :
    Set.InjOn (specialize (R := R) (N := N) b) {P | digitsBound b P} := by
  intro P hP Q hQ h
  ext d
  by_cases hd : ∀ i : Fin N, d i < b
  · rw [← coeff_specialize hP hd, ← coeff_specialize hQ hd, h]
  · rw [MvPolynomial.notMem_support_iff.mp (fun hm => hd (hP d hm)),
        MvPolynomial.notMem_support_iff.mp (fun hm => hd (hQ d hm))]

theorem specialize_monomial {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ)
    (d : Fin N →₀ ℕ) (a : R) :
    specialize b (MvPolynomial.monomial d a) = Polynomial.monomial (exponent b d) a := by
  change AddMonoidAlgebra.mapDomain (exponent b) (AddMonoidAlgebra.single d a) =
    AddMonoidAlgebra.single (exponent b d) a
  rw [AddMonoidAlgebra.mapDomain_single]

@[simp] theorem specialize_X {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ) (i : Fin N) :
    specialize (R := R) b (MvPolynomial.X i) = Polynomial.X ^ (b ^ (i : ℕ)) := by
  rw [MvPolynomial.X, specialize_monomial, Polynomial.X_pow_eq_monomial]
  congr 1
  classical
  simp [exponent, Finsupp.single_apply]

@[simp] theorem specialize_C {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ) (a : R) :
    specialize (N := N) b (MvPolynomial.C a) = Polynomial.C a := by
  rw [MvPolynomial.C_apply, specialize_monomial, map_zero, Polynomial.monomial_zero_left]

/-- Evaluating the Kronecker substitution amounts to assigning successive radix powers. -/
theorem specialize_eval {R : Type*} [CommSemiring R] (b : ℕ) (z : R) {N : ℕ}
    (p : MvPolynomial (Fin N) R) :
    (specialize b p).eval z = MvPolynomial.eval (fun i : Fin N => z ^ b ^ i.val) p := by
  have e : (Polynomial.evalRingHom z).comp (specialize (N := N) b) =
      MvPolynomial.eval (fun i : Fin N => z ^ b ^ i.val) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp
  exact DFunLike.congr_fun e p

/-- Kronecker substitution commutes with change of coefficients. -/
theorem map_specialize {R S : Type*} [CommSemiring R] [CommSemiring S] {N : ℕ}
    (f : R →+* S) (b : ℕ) (p : MvPolynomial (Fin N) R) :
    (specialize b p).map f = specialize b (MvPolynomial.map f p) := by
  have e : (Polynomial.mapRingHom f).comp (specialize (N := N) b) =
      (specialize (N := N) b).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp
  exact DFunLike.congr_fun e p

theorem specialize_smul {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ)
    (a : R) (P : MvPolynomial (Fin N) R) :
    specialize b (a • P) = a • specialize b P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, specialize_C, Polynomial.C_mul']

/-- A finite coefficient table preserves independence if the omitted coefficients vanish. -/
theorem linearIndependent_coefficient_rows {R ι : Type*} [CommSemiring R] [Fintype ι]
    {n : ℕ} {Q : ι → Polynomial R} {A : ι → Fin n → R} (h : LinearIndependent R Q)
    (inside : ∀ i j, A i j = (Q i).coeff j.val)
    (outside : ∀ i j, n ≤ j → (Q i).coeff j = 0) :
    LinearIndependent R A := by
  classical
  rw [Fintype.linearIndependent_iffₛ] at h ⊢
  intro a c he
  apply h a c
  ext j
  by_cases hj : j < n
  · simpa only [Finset.sum_apply, Pi.smul_apply, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, inside] using congrFun he ⟨j, hj⟩
  · simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, outside _ _ (Nat.le_of_not_gt hj),
      smul_zero, Finset.sum_const_zero]

/-- The finite list of original marked polynomials remains independent after specialization. -/
theorem linearIndependent_specialize {R ι : Type*} [CommSemiring R] [Fintype ι] {N b : ℕ}
    {P : ι → MvPolynomial (Fin N) R}
    (hP : ∀ i, digitsBound b (P i)) (hLI : LinearIndependent R P) :
    LinearIndependent R (fun i => specialize b (P i)) := by
  classical
  rw [Fintype.linearIndependent_iffₛ] at hLI ⊢
  have bounded (c : ι → R) : digitsBound b (∑ i, c i • P i) := by
    intro d hd
    by_contra h
    apply (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (P i).coeff d = 0 :=
      MvPolynomial.notMem_support_iff.mp (fun hm => h (hP i d hm))
    simp [hz]
  intro c e he
  apply hLI c e
  apply specialize_injOn (bounded c) (bounded e)
  simpa only [map_sum,specialize_smul] using he

theorem exponent_lt {N b : ℕ} {d : Fin N →₀ ℕ}
    (hd : ∀ i : Fin N, d i < b) : exponent b d < b ^ N :=
  (exponent_digits hd).1

theorem coeff_specialize_outside {R : Type*} [CommSemiring R] {N b : ℕ}
    {P : MvPolynomial (Fin N) R} (hP : digitsBound b P) {j : ℕ}
    (hj : b ^ N ≤ j) : (specialize b P).coeff j = 0 := by
  classical
  change Finsupp.mapDomain (exponent b) (AddMonoidAlgebra.coeff P) j = 0
  by_contra hn
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hn))
  exact (Nat.not_lt_of_le hj) (exponent_lt (hP d hd))

/-- The literal coefficient vectors, cut off at the common radix power, are independent. -/
theorem linearIndependent_coefficient_vectors {R ι : Type*} [CommSemiring R] [Fintype ι]
    {N b : ℕ} {P : ι → MvPolynomial (Fin N) R}
    (hP : ∀ i, digitsBound b (P i)) (hLI : LinearIndependent R P) :
    LinearIndependent R (fun (i : ι) (j : Fin (b ^ N)) => (specialize b (P i)).coeff j) := by
  exact linearIndependent_coefficient_rows (linearIndependent_specialize hP hLI)
    (fun _ _ => rfl) (fun i _ hj => coeff_specialize_outside (hP i) hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedKronecker
