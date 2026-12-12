import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorInverse

/-! Bound the coefficients read back from the trace solver. The input
is a bound on the target images and a comparison of their moments
with the solver's right-hand side. Neither the recovered denominator
nor a height estimate for the recovered polynomial is required. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianApproximateDeterminantConjugation (reciprocalBound)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds entry_bound_at)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_complement slot_range)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarCramerBound (cost residual)
open RationalGaussianEmbedding (embed embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorHankel (images close distances bounds rounded radius)
open TerminalGeneratorInverse (limit dual_entries)
open TerminalGeneratorRank (denominator)
open TerminalIndexedMatrix (mul lift)
open TerminalTraceGenerator (powers)
open TerminalTraceRecovery (vector at_vector moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualMatrix (A m : PTm n) := transpose (W A m) m m
def column (P m : PTm n) := lift (vector P m) m
def firstBody : PTm 2 := cell (var 1) (var 0) zero
def values (X m : PTm n) := sequence firstBody m X

def expected (A V m i : PTm n) := rowDot (dualMatrix A m) m V i
def observed (A P m i : PTm n) := cell (moments (powers A m) P m) i zero

def fits (A P V m D : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  distanceBounded (observed (Syn.shift A) (Syn.shift P) (Syn.shift m) (var 0))
    (expected (Syn.shift A) (Syn.shift V) (Syn.shift m) (var 0)) one (Syn.shift D))
def rhs (m H B : PTm n) := one + m*(pw H m*B)
def cap (m H Q B : PTm n) := cost m (radius m H+rhs m H B) (rhs m H B) (limit m H Q)

ipra_subst dualMatrix
ipra_subst column
ipra_subst values
ipra_subst expected
ipra_subst observed
ipra_subst fits [Syn.subst_shift,Syn.shift_subst]
ipra_subst rhs
ipra_subst cap

theorem values_at (X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (values X m) i ≐ cell X i zero := by
  refine (sequence_decode firstBody (x := X) hi).eqTrans ?_
  ipra_eval [firstBody]

theorem coefficient_at (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (column P m) i zero ≐ embed (entry P (slot m i)) :=
  (matrix_lookup _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqTrans
    (embed_congr (at_vector _ _ _ hi))

theorem dot (A X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rowDot A m (values X m) i ≐ cell (mul A X m) i zero := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqSymm
  unfold rowDot scalarDot
  ipra_qsum_congr [hj]
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (values_at _ _ _ hj)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem estimate (A v m B E D L s : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (h : Γ ⊢[PRAAx] entryBounds A m B) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] residual A v m E D) (r : Γ ⊢[PRAAx] reciprocalBound A m L) :
    Γ ⊢[PRAAx] bounded (entry v s) (cost m (B+E) E L) D := by
  refine GaussianScalarCramerBound.bound A v m (B+E) E D L s hs ?_ hD ?_ e r
  · unfold entryBounds rowBounds
    ipra_enter [hi,hj] with [h]
    exact bounded_radius_mono_one (le_add_right _ _) (entry_bound_at _ _ _ _ _ h hi hj)
  · ipra_le sl (zero_le (B*D)) + 𝔞 E*sl hD

theorem expected_bound (A V m H B i : PTm n)
    (h : Γ ⊢[PRAAx] entryBounds (dualMatrix A m) m (pw H m))
    (hv : Γ ⊢[PRAAx] images V m B) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (expected A V m i) (m*(pw H m*B)) one := by
  unfold expected rowDot
  ipra_qsum_bound (pw H m*B) one [hj] with [h,hv,hi]
  ipra_scope j sh Δ
  ipra_specialize hv at j as v with [hj] using [images]
  exact bound_congr (dot_body_at _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (entry_bound_at _ _ _ _ _ h hi hj) v)

theorem residual_of_fits (A P V m H B D : PTm n)
    (h : Γ ⊢[PRAAx] entryBounds (dualMatrix A m) m (pw H m))
    (hv : Γ ⊢[PRAAx] images V m B) (hD : Γ ⊢[PRAAx] le one D)
    (f : Γ ⊢[PRAAx] fits A P V m D) :
    Γ ⊢[PRAAx] residual (rounded A m) (values (column P m) m) m (rhs m H B) one := by
  unfold GaussianScalarCramerBound.residual
  ipra_enter [hi] with [h,hv,hD,f]
  ipra_scope i sh Δ shifting [A,P,V,m,H,B]
  ipra_specialize f at i as t with [hi] using [fits]
  have b := expected_bound A' V' m' H' B' i h hv hi
  exact bound_congr (dot (rounded A' m') (column P' m') m' i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hD t) b)

def small (P m C : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  bounded (cell (column (Syn.shift P) (Syn.shift m)) (var 0) zero) (Syn.shift C) one)

ipra_subst small [Syn.subst_shift,Syn.shift_subst]

theorem coefficients (A P V m H Q B D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (sep : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (denominator m H Q) D) (ok : Γ ⊢[PRAAx] close A m D)
    (hv : Γ ⊢[PRAAx] images V m B) (f : Γ ⊢[PRAAx] fits A P V m D) :
    Γ ⊢[PRAAx] small P m (cap m H Q B) := by
  have hD := le_trans (Common.one_le_succ _) pay
  have e := residual_of_fits A P V m H B D (dual_entries _ _ _ ha hH h) hv hD f
  have r := TerminalGeneratorInverse.hankel A m H Q D ha hH hQ h sep pay ok
  have b := (bounds A m H D ha hH h hD (distances A m D ha ok)).andE₂
  unfold small
  ipra_enter [hi] with [e,r,b] using [GaussianApproximateDeterminantConjugation.reciprocalBound]
  exact bound_congr (values_at _ _ _ hi) (.eqRefl _) (.eqRefl _)
    (estimate _ _ _ _ _ _ _ _ hi b (le_refl one) e r)

theorem descending (P m C i : PTm n) (h : Γ ⊢[PRAAx] small P m C) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (embed (entry P i)) C one := by
  have hs := slot_range m i hi
  ipra_specialize h at (slot m i) as b with [hs] using [small]
  have t := Foundations.SequenceComposition.entry_congr (Γ := Γ) (.eqRefl P) (slot_complement m i hi)
  exact bound_congr ((coefficient_at P m _ hs).eqTrans (embed_congr t)) (.eqRefl _) (.eqRefl _) b

#print axioms coefficients
#print axioms descending

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorCoefficients
