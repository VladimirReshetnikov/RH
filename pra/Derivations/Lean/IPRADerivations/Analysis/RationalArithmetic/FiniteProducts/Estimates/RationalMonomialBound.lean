import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalScaledGap
import IPRADerivations.Combinatorics.Multinomial.MonomialBound

/-! # One multinomial term for nonnegative rational inputs

The rational sum, product and powers operate on the original codes. The
product of the decoded denominators gives a common denominator Q, so both
sides of the comparison have a representation at scale Q^(∑ dᵢ). -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalMonomialBound

open_ipra
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Combinatorics.Multinomial
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open Products (fact)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply represents subst_represents)
open RationalCommonScale (product_represents)
open RationalConvexSecants (compare_same_from_natural)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product product_zero product_succ subst_product)
open RationalFiniteSum (denominator denominator_positive sum)
open RationalRepresentations (scalar_congr)
open RationalScalarPowerGaussianEmbedding (power subst_power rational_power_representation)
open RationalSignedInteger (natCode natCode_represents)
open private scaledBody scaled_represents sum_represents from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rational bases and natural exponents use independent parameters. -/
def powers (r d : PTm 2) : PTm 2 := power (fstB r) (sndB d)

theorem powers_at (r d : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers r d) i (pairT x y) ≐ power (inst2 r i x) (inst2 d i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (powers r d) ≐ _
  rw [powers,subst_power]
  change Γ ⊢[PRAAx] power (inst2 (fstB r) i (pairT x y)) (inst2 (sndB d) i (pairT x y)) ≐ _
  rw [inst2_fstB,inst2_sndB]
  ipra_rw [fst_pair,snd_pair] using [power]

/-- The actual normalized product has denominator dividing Q^(∑ dᵢ).
A representation suffices, so no input code needs to be in lowest terms. -/
theorem monomial_represents (r a d : PTm 2) (N x y z Q : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 r (var 0) (Syn.shift x)) (ZT.ofNat (inst2 a (var 0) (Syn.shift y))) (Syn.shift Q))) :
    Γ ⊢[PRAAx] represents (product (powers r d) N (pairT x z))
      (ZT.ofNat (ap2 (prodF (MonomialBound.mixed a d)) N (pairT y z))) (pw Q (ap2 (sumF d) N z)) := by
  ipra_induct_upto N (by trivial) using [subst_represents,subst_product,ZT.subst_ofNat]
  · exact scalar_congr (product_zero _ _).eqSymm (ZT.ofNat_congr (prod_zero _ _).eqSymm)
      ((congrAp2 powF (sum_zero _ _) (.eqRefl _)).eqTrans (pw_zero _)).eqSymm (natCode_represents one)
  · ipra_step [ih,_hi] using [subst_represents,subst_product,ZT.subst_ofNat]
    refine scalar_congr ?_ (ZT.ofNat_congr ?_) ?_
      (product_represents ih (rational_power_representation _ _ _ (inst2 d (var 0) (Syn.shift z))
        rows.atBoundedStep))
    · exact ((product_succ _ _ _).eqTrans (multiply_congr (.eqRefl _) (powers_at _ _ _ _ _))).eqSymm
    · exact ((prod_succ' _ _ _).eqTrans (congrMul (.eqRefl _) (MonomialBound.mixed_at _ _ _ _ _))).eqSymm
    · exact ((congrAp2 powF (sum_succ' _ _ _) (.eqRefl _)).eqTrans (pw_add _ _ _)).eqSymm

/-- A known degree and factorial cap give a bound with no denominator
hypotheses on the nonnegative rational bases. -/
theorem of_factorial_le (r d : PTm 2) (N x z : PTm n) {D F : PTm n}
    (positive : Γ ⊢[PRAAx] nonnegativeRows r N x)
    (degree : Γ ⊢[PRAAx] ap2 (sumF d) N z ≐ D)
    (cap : Γ ⊢[PRAAx] le (ap2 (prodF (factorials d)) N z) F) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact D)) (product (powers r d) N (pairT x z)))
      (multiply (natCode F) (power (sum r N x) D)) := by
  let Q := denominator r N x
  let y := pairT x Q
  let a := scaledBody r
  have hQ := denominator_positive (Γ := Γ) r N x
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 r (var 0) (Syn.shift x)) (ZT.ofNat (inst2 a (var 0) (Syn.shift y))) (Syn.shift Q)) := by
    refine .allImpI ?_
    simp only [y,Q,Syn.shift,subst_pairT,RationalFiniteSum.subst_denominator]
    exact scaled_represents _ _ _ _ Prf.hyp0 positive.allImpOpen
  have lhs := scalar_congr (.eqRefl _) (ZT.eq_refl _) (congrAp2 powF degree (.eqRefl Q))
    (monomial_represents r a d N x y z Q rows)
  have rhs := rational_power_representation _ _ _ D (sum_represents r a N x y Q hQ rows)
  exact compare_same_from_natural _ _ _ _ _ (pw_one_le hQ D)
    (RationalCommonScale.scaled_represents _ lhs) (RationalCommonScale.scaled_represents _ rhs)
    (MonomialBound.of_factorial_le a d N y z degree cap)

theorem finite (r d : PTm 2) (N x z : PTm n) (positive : Γ ⊢[PRAAx] nonnegativeRows r N x) :
    let D := ap2 (sumF d) N z
    let F := ap2 (prodF (factorials d)) N z
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact D)) (product (powers r d) N (pairT x z)))
      (multiply (natCode F) (power (sum r N x) D)) :=
  of_factorial_le r d N x z positive (.eqRefl _) (le_refl _)

#print axioms powers_at
#print axioms monomial_represents
#print axioms of_factorial_le
#print axioms finite

end LeanProofs.IPRA.Analysis.RationalMonomialBound
