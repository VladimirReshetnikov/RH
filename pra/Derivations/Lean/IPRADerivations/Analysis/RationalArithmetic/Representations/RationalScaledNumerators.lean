import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalListScale

/-! # Strict positivity and scaled common denominators

A strict sign follows from the cross multiplication in a rational
representation. Multiplying a common denominator by an extra factor
allows the same list of terms to be used at a prescribed scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCommonScale

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (represents)
open RationalDivision (positive)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (positive_nonneg)
open RationalSupMetric (numeratorOf denominatorOf denominatorOf_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X D a N : PTm n} {u : ZT n}

private theorem balance (hx : Γ ⊢[PRAAx] represents X u D) :
    Γ ⊢[PRAAx] u.pos * denominatorOf X + (numeratorOf X).neg * D ≐
      u.neg * denominatorOf X + (numeratorOf X).pos * D := by
  have e := ZT.toZ_eq hx
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e
  simp only [ZT.toZ] at e
  ipra_lc e

/-- Strict positivity of a supplied numerator already rules out a zero scale. -/
theorem positive_of_signed (hx : Γ ⊢[PRAAx] represents X u D)
    (hu : Γ ⊢[PRAAx] lt u.neg u.pos) : Γ ⊢[PRAAx] positive X := by
  apply Order.lt_of_mul_lt_mul_right (c := D)
  have h := Order.mul_lt_mul_right (denominatorOf_positive X) hu
  ipra_le sl h with natEq (balance hx).eqSymm

theorem signed_positive (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] represents X u D)
    (hp : Γ ⊢[PRAAx] positive X) : Γ ⊢[PRAAx] lt u.neg u.pos := by
  apply Order.lt_of_mul_lt_mul_right (c := denominatorOf X)
  have h := Order.mul_lt_mul_right hD hp
  ipra_le sl h with natEq (balance hx)

theorem positive_of_numerator (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D)
    (ha : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] positive X :=
  positive_of_signed hx ha

theorem numerator_positive (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D) (hp : Γ ⊢[PRAAx] positive X) :
    Γ ⊢[PRAAx] le one a :=
  signed_positive hD hx hp

theorem dvd_mul_common (N : PTm n) (xs : List (PTm n)) (mem : X ∈ xs) :
    Γ ⊢[PRAAx] dvd (denominatorOf X) (N * common xs) :=
  dvd_congr (mul_comm (common xs) N) (dvd_mul_all N (dvd_common xs mem))

theorem mul_common_positive (xs : List (PTm n)) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (N * common xs) :=
  Common.one_le_mul _ _ hN (common_positive xs)

theorem mul_common_represents (N : PTm n) (xs : List (PTm n))
    (hx : Γ ⊢[PRAAx] rationalLE scalarZero X) (mem : X ∈ xs) :
    Γ ⊢[PRAAx] represents X (ZT.ofNat (natPart (N * common xs) X)) (N * common xs) :=
  natPart_represents (dvd_mul_common N xs mem) hx

theorem mul_common_of_positive (xs : List (PTm n)) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] positive X) (mem : X ∈ xs) :
    Γ ⊢[PRAAx] represents X (ZT.ofNat (natPart (N * common xs) X)) (N * common xs) ⋏
      le one (natPart (N * common xs) X) := by
  have hr := mul_common_represents N xs (positive_nonneg hp) mem
  exact .andI hr (numerator_positive (mul_common_positive xs hN) hr hp)

#print axioms positive_of_signed
#print axioms signed_positive
#print axioms positive_of_numerator
#print axioms numerator_positive
#print axioms dvd_mul_common
#print axioms mul_common_positive
#print axioms mul_common_represents
#print axioms mul_common_of_positive

end LeanProofs.IPRA.Analysis.RationalCommonScale
