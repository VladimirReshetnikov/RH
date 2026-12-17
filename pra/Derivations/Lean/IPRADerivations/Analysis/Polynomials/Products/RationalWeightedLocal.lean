import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Core.SpecializeTactic

/-! Local integrality with a rational multiplier. Only the scaled
value has to be integral. In particular the multiplier can have a
denominator divisible by the prime itself. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalWeightedLocal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalAlgebra (multiply_add multiply_negative multiply_associative multiply_congr multiply_commutative)
open RationalArithmetic (add negative multiply subst_multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add integral_negative integral_multiply)
open RationalGaussianEmbedding (scalarZero scalarOne embed_multiply)
open RationalDivision (multiply_zero_right multiply_one_right multiply_recode_left)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalScalarPowerGaussianEmbedding (power power_embedding power_canonical)
open RationalIntegralBuffers (transfer integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weighted (p c z : PTm n) := integral p (multiply c z)

def coefficients (p c C H : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶
    weighted (Syn.shift p) (Syn.shift c) (entry (Syn.shift C) (var 0)))

ipra_subst weighted [subst_integral,subst_multiply]
ipra_subst coefficients [subst_weighted,subst_lt,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem get (p c C H i : PTm n) (h : Γ ⊢[PRAAx] coefficients p c C H) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] weighted p c (entry C i) := by
  ipra_specialize h at i as v with [hi] using [coefficients,subst_weighted,subst_entry]
  exact v

theorem congr {a b x y : PTm n} (p : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (hxy : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] weighted p b y) : Γ ⊢[PRAAx] weighted p a x :=
  transfer _ (multiply_congr hab hxy) h

theorem ordinary (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] weighted p scalarOne x :=
  integral_multiply _ _ _ hp (integer _ _ hp) h

theorem strip (p c x : PTm n) (h : Γ ⊢[PRAAx] weighted p (multiply c scalarOne) x) :
    Γ ⊢[PRAAx] weighted p c x :=
  transfer _ ((multiply_congr (multiply_one_right c) (.eqRefl x)).eqTrans
    (multiply_recode_left c x)).eqSymm h

theorem empty (p c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] weighted p c scalarZero :=
  transfer _ (multiply_zero_right c) (integer _ _ hp)

theorem sum (p c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] weighted p c x) (hy : Γ ⊢[PRAAx] weighted p c y) :
    Γ ⊢[PRAAx] weighted p c (add x y) :=
  transfer _ (multiply_add _ _ _) (integral_add _ _ _ hp hx hy)

theorem negate (p c x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] weighted p c x) : Γ ⊢[PRAAx] weighted p c (negative x) :=
  transfer _ (multiply_negative _ _) (integral_negative _ _ hp hx)

theorem right (p c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] weighted p c x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] weighted p c (multiply x y) :=
  transfer _ (multiply_associative _ _ _).eqSymm (integral_multiply _ _ _ hp hx hy)

theorem left (p c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] weighted p c y) :
    Γ ⊢[PRAAx] weighted p c (multiply x y) :=
  congr _ (.eqRefl _) (multiply_commutative _ _) (right _ _ _ _ hp hy hx)

theorem product (p a b x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] weighted p a x) (hy : Γ ⊢[PRAAx] weighted p b y) :
    Γ ⊢[PRAAx] weighted p (multiply a b) (multiply x y) := by
  have swap := (multiply_associative (Γ := Γ) b x y).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
  exact transfer _ ((multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) swap).eqTrans (multiply_associative _ _ _).eqSymm))
    (integral_multiply _ _ _ hp hx hy)

theorem powers (q a b : PTm n) :
    Γ ⊢[PRAAx] power q (a+b) ≐ multiply (power q a) (power q b) := by
  refine canonical_equal_of_embedding _ _ (power_canonical _ _)
    (multiply_guard _ _) ?_
  exact (power_embedding _ _).eqTrans ((GaussianRationalPowerAlgebra.power_add _ _ _).eqTrans
    ((qmul_congr (power_embedding _ _).eqSymm (power_embedding _ _).eqSymm).eqTrans
      (embed_multiply _ _).eqSymm))

theorem compose (p q a b x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] weighted p (power q a) x) (hy : Γ ⊢[PRAAx] weighted p (power q b) y) :
    Γ ⊢[PRAAx] weighted p (power q (a+b)) (multiply x y) :=
  congr _ (powers q a b) (.eqRefl _) (product _ _ _ _ _ hp hx hy)

#print axioms strip
#print axioms empty
#print axioms compose

end LeanProofs.IPRA.Analysis.RationalWeightedLocal
