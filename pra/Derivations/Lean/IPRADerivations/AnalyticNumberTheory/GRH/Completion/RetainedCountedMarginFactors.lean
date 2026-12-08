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

private theorem double_index (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] monus N (succ (monus N (succ i))) ≐ i :=
  (congrMonus (Totatives.split_lt hi) (.eqRefl _)).eqTrans (add_monus' _ _)

private theorem reversed_entry (U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length U)) :
    Γ ⊢[PRAAx] entry (reverse U) (monus (length U) (succ i)) ≐ entry U i := by
  let N := length U
  have h := sequence_decode reverseBody (x := U) (Common.monus_succ_lt N i hi)
  have e := entry_congr (.eqRefl U) (double_index N i hi)
  have h' : Γ ⊢[PRAAx] entry (reverse U) (monus N (succ i)) ≐
      entry U (monus N (succ (monus N (succ i)))) := by
    simpa [reverse, reverseBody, inst2, N] using h
  exact h'.eqTrans e

private theorem reversed_product (U z : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product (reverse U) (length U) z ≐
      linearProduct U (length U) z := by
  let i : PTm (n+1) := var 0
  let V := Syn.shift U
  let y := Syn.shift z
  let law := factors (reverse V) (length V) y i ≐ linearProduct V i y
  suffices h : Γ ⊢[PRAAx] law.subst (Syn.inst (length U)) by
    simpa [law, V, y, i, GaussianRationalReconstruction.product] using h
  refine qfIndUpTo (length U) trivial ?_ ?_
  · have z₀ := (factors_zero (Γ := Γ) (reverse U) (length U) z).eqTrans
      (product_zero linearBody (pairT U z)).eqSymm
    simpa [law, V, y, i, linearProduct] using z₀
  · simp [law, V, y, i]
    refine .impI ?_
    let Δ := lt i (length V) :: law :: Γ.map Fm.shift
    have e : Δ ⊢[PRAAx] entry (reverse V) (monus (length V) (succ i)) ≐ entry V i :=
      reversed_entry V i Prf.hyp0
    have read := (linear_at (Γ := Δ) V y i).eqTrans (qsub_congr (.eqRefl _) e.eqSymm)
    simpa [Δ, i, V, y, law, Syn.shift, linearProduct] using (factors_succ (Γ := Δ) (reverse V) (length V) y i).eqTrans
      ((qmul_congr read.eqSymm Prf.hyp1).eqTrans
        ((qmul_commutative _ _).eqTrans
          (product_succ linearBody i (pairT V y)).eqSymm))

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
      qmul (evaluate (outsidePolynomial K a) z) (linearProduct (selected K) (length (selected K)) z) := by
  let A := linearProduct (selected K) (length (selected K)) z
  let B := linearProduct (outward K) (length (outward K)) z
  have swap : Γ ⊢[PRAAx] qmul a (qmul A B) ≐ qmul (qmul a B) A :=
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans (qmul_associative _ _ _).eqSymm
  exact h.eqTrans ((qmul_congr (.eqRefl _) (linear_partition _ _)).eqTrans
    (swap.eqTrans (qmul_congr (outside_product K a z).eqSymm (.eqRefl _))))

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
  refine .allI ?_
  have hK' : Γ.map Fm.shift ⊢[PRAAx] canonicalCoefficients (Syn.shift K) := by
    simpa only [Fm.shift, Syn.shift, subst_canonicalCoefficients] using hK.shift
  simpa only [Syn.shift, subst_remainder, subst_selected, subst_outward] using
    (remainder_readback (Γ := Γ.map Fm.shift) (Syn.shift K) (Syn.shift a) (var 0) hK')

theorem remainder_length (K a : PTm n) :
    Γ ⊢[PRAAx] length (remainder K a) ≐ succ (length (outward K)+length (selected K)) :=
  GaussianRationalPolynomialProduct.product_length _ _ _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginFactors
