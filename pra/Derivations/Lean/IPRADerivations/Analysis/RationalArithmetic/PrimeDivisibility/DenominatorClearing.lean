import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator
import IPRADerivations.DiophantineNumberTheory.MinkowskiCenters

/-! # Clearing a rational code by any multiple of its denominator -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)
open RationalArithmetic (multiply multiply_guard represents)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalIntegerNormalization (integerCode normalize normalize_preserves_value normalize_integer)
open RationalSignedCommonDenominator (represented_normalize)
open RationalNormalForm (denominator_positive)
open RationalRepresentations (represents_self represents_multiply)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (rational_cross)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_represents (c x y D : PTm n) (a : ZT n)
    (h : Γ ⊢[PRAAx] represents x a D)
    (eq : Γ ⊢[PRAAx] rationalEq y (multiply (normalize (ZT.ofNat c) one) x)) :
    Γ ⊢[PRAAx] represents y (ZT.ofNat c*a) D := by
  let t := multiply (normalize (ZT.ofNat c) one) x
  have scalar : Γ ⊢[PRAAx] represents (normalize (ZT.ofNat c) one) (ZT.ofNat c) one :=
    normalize_preserves_value _ _ (le_refl one)
  have prod := represents_multiply _ _ _ _ _ _ scalar h
  have cross := rational_cross y t eq
  apply integer_cancel (denominatorOf t) _ _ (denominator_positive t)
  ipra_lc [represents] 𝔞 (denominatorOf y) * ZT.toZ_eq prod - 𝔞 D * ZT.toZ_eq cross

def residue (q t : PTm n) := pairRepresentative q (fstT t)
ipra_subst residue [subst_pairRepresentative]

def cleared (q D t : PTm n) :=
  quo D (denominatorOf t) * residue q t
ipra_subst cleared [subst_denominatorOf,subst_residue]

theorem remove_denominator (t : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (denominatorOf t)) t ≐ integerCode (numeratorOf t) := by
  have v := scaled_represents (Γ := Γ) (denominatorOf t) t _ _ _
    (represents_self t) (RationalArgmin.rationalEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl _))
  exact (represented_normalize _ _ _ (denominator_positive _) (multiply_guard _ _) v).eqTrans
    (normalize_integer _ _ _ (denominator_positive _) (.eqRefl _))

theorem cleared_agreement (p k D t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] D ≐ denominatorOf t * quo D (denominatorOf t)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode D) t) (natCode (cleared (pw p k) D t)) := by
  let u := quo D (denominatorOf t)
  have e : Γ ⊢[PRAAx] multiply (natCode D) t ≐ multiply (natCode u) (integerCode (numeratorOf t)) :=
    (multiply_congr ((natCode_congr (h.eqTrans (mul_comm _ _))).eqTrans
      (natCode_multiply _ _).eqSymm) (.eqRefl _)).eqTrans
        ((multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) (remove_denominator _)))
  exact agree_congr e.eqSymm (natCode_multiply _ _)
    (agree_integral_factor hp (nat_integral p u hp) (reverse_agreement hp (pair_agreement p k (fstT t) hp)))

#print axioms remove_denominator
#print axioms cleared_agreement

#print axioms scaled_represents

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
