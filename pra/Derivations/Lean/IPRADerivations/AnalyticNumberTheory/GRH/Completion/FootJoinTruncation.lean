import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementTurn
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBufferEquality

/-!
# Lowering the degree of a quadrature polynomial: the truncation, and its tail on the inner disk

Notation of `PrimeRemainderLaplaceCoefficientBuffer` and `AnchorGermTruncation`:
`buffer w a d N x` is the list of the moments `c_j = Σ_{i<N} w_i·a_i^j/j!`, `j ≤ d`, of a
quadrature (the Taylor polynomial of degree `d` of `ζ ↦ Σ_i w_i·e^{ζ·a_i}`);
`truncatedTable P D d` keeps the coefficients of the degrees `0, …, d` of a table of degree `D`;
`FinitePolePilotDisk.innerAgreement F C p` is `|F(u/8) − C(u/8)| ≤ 2^-p` for `|u| ≤ 1`.

## Results (arbitrary programs and terms, arbitrary context)

* `buffer_entry`: the entry `i ≤ d` of `buffer w a d N x` is the moment of the exponent `d ∸ i`;
  `buffer_entries_canonical`: the entries are canonical
  (`GaussianRationalSyntheticDivision.canonicalCoefficients`), with no hypothesis;
* `truncated_buffer`: **for `K ≤ d`, `truncatedTable (buffer w a d N x) d K ≐ buffer w a K N x`**:
  the quadrature polynomial of the lower degree IS the truncation, as a coefficient list (the
  moments do not depend on the degree);
* `truncation_inner`: `truncationClose P D d e` (closeness `2^-e` on the unit disk) gives
  `innerAgreement P (truncatedTable P D d) e`;
* `buffer_degree_down`: **for `K ≤ d`, a cap `|F_d| ≤ A/B` of the polynomial of the degree `d` on
  `|ζ| ≤ R`, `2 ≤ R`, and the guard `(d ∸ K)·A·2^e ≤ B·2^(K+1)` give
  `innerAgreement (buffer w a K N x) (buffer w a d N x) e`**: the loss of lowering the degree from
  `d` to `K` is at most `(d ∸ K)·A/(B·2^(K+1))` on the unit disk, hence on the inner disk.

Not proved here (named hypotheses): `K ≤ d`, `1 ≤ B`, `2 ≤ R`, the cap `wide` of the polynomial of
the higher degree on `|ζ| ≤ R`, and the guard. Nothing is proved for raising the degree: the
moments of the orders `d < j ≤ K` are not entries of `buffer w a d N x`, and a bound for them needs
bounds of the weights and of the arguments on the node range (or a cap of the polynomial of the
higher degree), not a cap of the polynomial of the degree `d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalMetric (bounded subst_bounded)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderLaplaceCoefficientBuffer (data subst_data coefficientBody buffer subst_buffer
  buffer_length)
open PrimeRemainderLaplaceCoefficientBufferEquality (body_at)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement)
open AnchorGermTruncation (truncatedTable subst_truncatedTable truncationClose
  subst_truncationClose close_at truncation_close_unit)
open VerticalAgreementTurn (inner_point_unit)
open FootJoinAgreement (inner_symm inner_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The entries of the buffer -/

/-- The entry `i ≤ d` of the buffer is the moment of the exponent `d ∸ i`. -/
theorem buffer_entry (w a : PTm 2) (d N x i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (buffer w a d N x) i ≐ column (matrix w a) (monus d i) N x :=
  (sequence_decode (coefficientBody w a) (x := data d N x) (Common.lt_succ_of_le hi)).eqTrans
    (body_at w a d N x i)

/-- The entries of the buffer are canonical. -/
theorem buffer_entries_canonical (w a : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients (buffer w a d N x) := by
  unfold GaussianRationalSyntheticDivision.canonicalCoefficients
  ipra_enter [hi] using [subst_buffer, subst_length]
  have hl := Order.le_of_lt_succ (lt_congr (.eqRefl _) (buffer_length w a _ _ _) hi)
  exact canonical_congr (buffer_entry w a _ _ _ (var 0) hl) (sum_canonical _ _ _)

/-! ### The polynomial of a lower degree is the truncation -/

/-- **The quadrature polynomial of the degree `K ≤ d` is the truncation of the polynomial of the
degree `d`**, as a coefficient list. -/
theorem truncated_buffer (w a : PTm 2) (d K N x : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] truncatedTable (buffer w a d N x) d K ≐ buffer w a K N x := by
  show Γ ⊢[PRAAx] sequence GaussianPolynomialLowPrefix.body (succ K)
      (GaussianPolynomialLowPrefix.data (buffer w a d N x) d K) ≐
    sequence (coefficientBody w a) (succ K) (data K N x)
  refine sequence_equal _ _ _ _ _ ?_
  unfold agree
  ipra_enter [_hi] with [hK] using [GaussianPolynomialLowPrefix.subst_data, subst_data, subst_buffer]
  refine (GaussianPolynomialLowPrefix.body_at _ _ _ (var 0)).eqTrans
    ((buffer_entry w a _ _ _ _ (Common.monus_le_self _ _)).eqTrans
      (.eqTrans ?_ (body_at w a _ _ _ (var 0)).eqSymm))
  ipra_congr (column (matrix w a) (var 0) (var 1) (var 2) : PTm 3)
    with [GaussianRationalMonicReconstruction.complement _ _
      (le_trans (Common.monus_le_self _ (var 0)) hK), .eqRefl _, .eqRefl _]

/-! ### The tail on the inner disk -/

/-- Closeness of a table and its truncation on the unit disk gives the agreement on the inner
disk. -/
theorem truncation_inner (P D d e : PTm n) (h : Γ ⊢[PRAAx] truncationClose P D d e) :
    Γ ⊢[PRAAx] innerAgreement P (truncatedTable P D d) e := by
  unfold innerAgreement
  ipra_enter [hu] with [h] using [subst_bounded, subst_truncationClose, subst_truncatedTable,
    subst_radiusPoint, subst_unit]
  exact close_at _ _ _ _ _ h (inner_point_unit (var 0) hu)

/-- **Lowering the degree of a quadrature polynomial from `d` to `K ≤ d`**: the two polynomials
agree on the inner disk within `2^-e`, if the polynomial of the degree `d` is at most `A/B` on
`|ζ| ≤ R`, `2 ≤ R`, and `(d ∸ K)·A·2^e ≤ B·2^(K+1)`. -/
theorem buffer_degree_down (w a : PTm 2) (d K N x A B R e : PTm n)
    (hK : Γ ⊢[PRAAx] le K d) (hB : Γ ⊢[PRAAx] le one B) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (wide : Γ ⊢[PRAAx] diskCap (buffer w a d N x) R one A B)
    (guard : Γ ⊢[PRAAx] le (monus d K*A*unit e) (B*unit (succ K))) :
    Γ ⊢[PRAAx] innerAgreement (buffer w a K N x) (buffer w a d N x) e :=
  inner_symm _ _ _
    (inner_congr _ _ _ _ _ _ (.eqRefl _) (truncated_buffer w a d K N x hK) (.eqRefl _)
      (truncation_inner _ d K e
        (truncation_close_unit _ d K A B R e (buffer_length w a d N x)
          (buffer_entries_canonical w a d N x) hK hB hR wide guard)))

#print axioms buffer_entries_canonical
#print axioms truncated_buffer
#print axioms truncation_inner
#print axioms buffer_degree_down

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinTruncation
