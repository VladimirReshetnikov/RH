import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRemainderNormMargin

/-!
# Selected and outward factors of an arbitrary normalized root packet

Let `K` be a list of canonical Gaussian rationals (a root packet in the normalized counted disk)
and `a` a Gaussian rational (the leading coefficient on that chart). The existing partition
`CountedDiskNormalizedRootPartition` splits `K` into the roots `selected K` of radius at most
`14/15` and the remaining roots `outward K`. This module proves, for every polynomial table `P`
with

  `P(z) = a · ∏_{ρ ∈ K} (z − ρ)`,

the three facts the counted margin consumes:

* `selected_factorization`: `P(z) = C(z) · ∏_{ρ ∈ selected K} (z − ρ)`, where
  `C = outsidePolynomial K a` is the coefficient table of `a · ∏_{ρ ∈ outward K} (z − ρ)`;
* `outside_length`: `C` has `length (outward K) + 1` coefficients;
* `normalized_remainder`: the Blaschke remainder `remainder K a` of `C` against the selected
  roots satisfies the multiplicative normalization `G(chart z) = G(0) · affineProduct(z)` at every
  argument, the input of `CountedDiskRemainderNormMargin.remainder_lower`.

The module `CountedDiskPrincipalSelectedFactors` proves the same statements for the principal
packet only (its arguments are the principal split parameters). Here the packet is arbitrary, so
the statements apply to the split of a retained nonprincipal table.

Nothing is assumed beyond the displayed product formula for `P` and canonicity of `K`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer)
open CountedDiskMercatorFactor (chartPoint)
open CountedDiskMercatorNormalization (affineProduct remainder_normalized)
open CountedDiskMercatorSchedule (outsideRoots)
open CountedDiskNormalizedRootPartition (filtered_canonical selected outward selected_radii outward_radii
  linear_partition subst_selected subst_outward)
open CountedDiskRemainderNormMargin (normalization)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReconstruction (reconstruct reconstruct_length factors factors_zero factors_succ product_evaluation)
open GaussianRationalSyntheticDivision (canonicalCoefficients subst_canonicalCoefficients qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The list `U` read from its last entry to its first. -/
def reverseBody : PTm 2 := entry (var 1) (monus (length (var 1)) (succ (var 0)))
def reverse (U : PTm n) : PTm n := sequence reverseBody (length U) U

ipra_subst reverse

private theorem reversed_entry (U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length U)) :
    Γ ⊢[PRAAx] entry (reverse U) (monus (length U) (succ i)) ≐ entry U i := by
  refine .eqTrans ?_
    (entry_congr (.eqRefl U) ((congrMonus (Totatives.split_lt hi) (.eqRefl _)).eqTrans (add_monus' _ _)))
  simpa [reverse, reverseBody, inst2] using
    sequence_decode reverseBody (x := U) (Common.monus_succ_lt (length U) i hi)

private theorem reversed_product (U z : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product (reverse U) (length U) z ≐
      linearProduct U (length U) z := by
  unfold GaussianRationalReconstruction.product
  ipra_qfind_upto (length U) with
    (factors (reverse (Syn.shift U)) (length (Syn.shift U)) (Syn.shift z) (var 0) ≐
      linearProduct (Syn.shift U) (var 0) (Syn.shift z)) [linearProduct]
  · exact (factors_zero (reverse U) (length U) z).eqTrans (product_zero linearBody (pairT U z)).eqSymm
  · ipra_step [ih, hlt]
    exact (factors_succ (reverse (Syn.shift U)) (length (Syn.shift U)) (Syn.shift z) (var 0)).eqTrans
      ((qmul_congr
          ((linear_at (Syn.shift U) (Syn.shift z) (var 0)).eqTrans
            (qsub_congr (.eqRefl _) (reversed_entry (Syn.shift U) (var 0) hlt).eqSymm)).eqSymm
          ih).eqTrans
        ((qmul_commutative _ _).eqTrans
          (product_succ linearBody (var 0) (pairT (Syn.shift U) (Syn.shift z))).eqSymm))

/-- The coefficient table of `a · ∏ (z − ρ)` over the outward roots `ρ` of the packet `K`. -/
def outsidePolynomial (K a : PTm n) : PTm n :=
  let U := outward K
  let N := length U
  scaled (reconstruct (reverse U) N N) a

ipra_subst outsidePolynomial [GaussianRationalCoefficientScaling.subst_scaled,
  GaussianRationalReconstruction.subst_reconstruct, subst_reverse, subst_outward]

/-- The Blaschke remainder of the outward polynomial against the selected roots. -/
def remainder (K a : PTm n) : PTm n :=
  remainderBuffer (outsidePolynomial K a) (selected K) (length (outward K)) (length (selected K))

ipra_subst remainder [CountedDiskBlaschkeRemainderPolynomial.subst_remainderBuffer,
  subst_outsidePolynomial, subst_selected, subst_outward]

theorem outside_length (K a : PTm n) :
    Γ ⊢[PRAAx] length (outsidePolynomial K a) ≐ succ (length (outward K)) :=
  (scaled_length _ _).eqTrans (reconstruct_length _ _ _)

theorem outside_product (K a z : PTm n) :
    Γ ⊢[PRAAx] evaluate (outsidePolynomial K a) z ≐
      qmul a (linearProduct (outward K) (length (outward K)) z) :=
  (evaluation_linearity _ _ _).eqTrans (qmul_congr (.eqRefl _)
    ((product_evaluation _ _ _).eqTrans (reversed_product _ _)))

/-- The selected roots lie in the disk of radius `14/15`. -/
theorem selected_root_radii (K : PTm n) (hK : Γ ⊢[PRAAx] canonicalCoefficients K) :
    Γ ⊢[PRAAx] rootRadii (selected K) (length (selected K)) :=
  selected_radii K hK

/-- **Factorization into selected roots times the outward polynomial.** -/
theorem selected_factorization (P K a z : PTm n)
    (h : Γ ⊢[PRAAx] evaluate P z ≐ qmul a (linearProduct K (length K) z)) :
    Γ ⊢[PRAAx] evaluate P z ≐
      qmul (evaluate (outsidePolynomial K a) z) (linearProduct (selected K) (length (selected K)) z) :=
  h.eqTrans ((qmul_congr (.eqRefl _) (linear_partition _ _)).eqTrans
    (((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans (qmul_associative _ _ _).eqSymm).eqTrans
      (qmul_congr (outside_product K a z).eqSymm (.eqRefl _))))

/-- The multiplicative normalization of the remainder at one argument. -/
theorem remainder_readback (K a z : PTm n) (hK : Γ ⊢[PRAAx] canonicalCoefficients K) :
    Γ ⊢[PRAAx] evaluate (remainder K a) (chartPoint z) ≐
      qmul (evaluate (remainder K a) qzero) (affineProduct (selected K) (outward K) z) :=
  remainder_normalized (outsidePolynomial K a) (selected K) (outward K) (length (outward K)) a z
    (outside_length K a) (outward_radii K) (filtered_canonical _ _ hK)
    (outside_product K a (chartPoint z)) (outside_product K a qzero)

/-- The multiplicative normalization of the remainder, universally in the argument. -/
theorem normalized_remainder (K a : PTm n) (hK : Γ ⊢[PRAAx] canonicalCoefficients K) :
    Γ ⊢[PRAAx] normalization (remainder K a) (selected K) (outward K) := by
  unfold normalization
  ipra_enter with [hK]
  exact remainder_readback _ _ (var 0) hK

theorem remainder_length (K a : PTm n) :
    Γ ⊢[PRAAx] length (remainder K a) ≐ succ (length (outward K)+length (selected K)) :=
  GaussianRationalPolynomialProduct.product_length _ _ _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginFactors
