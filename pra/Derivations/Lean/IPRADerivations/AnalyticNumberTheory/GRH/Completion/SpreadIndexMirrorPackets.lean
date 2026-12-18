import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTolerance

/-! # Conjugate packets for a shared selected basis

Use the dictionary on the original packet addresses before installing
the rational basis on both sides. The dictionary acts on every auxiliary
column, and only on the template of the selected block. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 10200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (flag long short)
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMetric (distanceBounded)
open RationalArithmetic (select select_one select_zero)
open RationalConstantMatrix (segment subst_segment)
open TableAddress (addresses)
open TerminalCrossStack (subst_adjust)
open TerminalGeneratorCoordinate (rate directRate)
open TerminalGeneratorProjection (error)
open TerminalThetaPolynomial (assemble_selected assemble_auxiliary)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F L m u i W D P c k N G X r B R t j o Y : PTm n}

private def reflectedBody : PTm 3 :=
  let w := fstT (fstT (var 2))
  let p := sndT (fstT (var 2))
  let a := fstT (sndT (var 2))
  let b := sndT (sndT (var 2))
  let z := cell p (var 0) (var 1)
  select (flag (sndT b) (var 1)) (direct w z (fstT a) (sndT a))
    (selected w z (fstT a) (sndT a) (fstT b))

def reflectedPackets (W D P c k N G X r : PTm n) :=
  table reflectedBody c k (pairT (pairT (redirect W D) P) (pairT (pairT N G) (pairT X r)))

ipra_subst reflectedPackets [subst_redirect]

theorem reflected_at (W D P N G X r : PTm n) (ht : Γ ⊢[PRAAx] lt t c)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (reflectedPackets W D P c k N G X r) t j ≐
      select (flag r j) (direct (redirect W D) (cell P t j) N G) (mirror W D (cell P t j) N G X) := by
  refine (table_lookup reflectedBody c k _ t j ht hj).eqTrans ?_
  ipra_eval [reflectedBody,mirror]

private theorem direct_rate_le (G B : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (directRate one B G) (rate one B G X) := by
  unfold directRate rate
  let e := error one one B B
  have h : Γ ⊢[PRAAx] le e (X*e*(one+B)) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] one*e*one ≐ e) (.eqRefl _)
      (Common.mul_le_mul (mul_le_mul_right e hx) (le_add_right _ _))
  exact mul_le_mul_left G (le_trans h (le_add_right _ _))

theorem reflected_cell (F u P : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] le r k) (hx : Γ ⊢[PRAAx] le one X)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (p : Γ ⊢[PRAAx] pairedPool (pool F m L u) D m i one B (pairedPrecision B G X R))
    (hR : Γ ⊢[PRAAx] le one R) (ht : Γ ⊢[PRAAx] lt t (N*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    let W := pool F m L u
    let z := fun A => cell (addressTable W (basisPackets A c k X r o) m i c N k G X r) t j
    Γ ⊢[PRAAx] distanceBounded (point (z (reflectedPackets W D P c k N G X r))) (z P) one R := by
  intro W z
  have h := paired_positive B G X R hR
  have hc := class_lt ht
  have ha := slot_lt ht
  refine unit_transfer _ _ B G X R hR ?_
  ipra_cases (lt_or_le j r) as [early,late] with [hi,hr,hx,stored,p,h,ht,hj,hc,ha]
  · have e := (reflected_at W D P N G X r hc (lt_of_le_of_lt (zero_le _) hj)).eqTrans
      (select_one _ _ _ (short _ _ (lt_of_le_of_lt (zero_le _) early)))
    have read (A : PTm n) := primary_address W (basisPackets A c k X r o) m i c N k G X r t j _ ht hj early
      (assemble_selected A (addresses o X r) X hc hr early)
    have a := read (reflectedPackets W D P c k N G X r)
    ipra_rw [e] at a using [TerminalGeneratorCoordinate.subst_projected,subst_selected,
      TerminalThetaPolynomial.subst_withSupport]
    exact distance_congr (point_congr a.eqSymm) (read P).eqSymm (.eqRefl _) (.eqRefl _)
      (fixed_projection F u (cell P (quo t N) zero) G hi stored p h ha early).andE₁
  · have e := (reflected_at W D P N G X r hc hj).eqTrans (select_zero _ _ _ (long _ _ late))
    have read (A : PTm n) := extra_address W (basisPackets A c k X r o) m i c N k G X r t j _ ht hj late
      (assemble_auxiliary A (addresses o X r) X hc hj late)
    have a := read (reflectedPackets W D P c k N G X r)
    ipra_rw [e] at a using [TerminalGeneratorCoordinate.subst_direct,subst_direct]
    exact distance_congr (point_congr a.eqSymm) (read P).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same h (direct_rate_le G B hx) (mirror_direct (cell P (quo t N) j) G p h ha).andE₁)

theorem reflected_fit (F u P c N : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] le r k) (hx : Γ ⊢[PRAAx] le one X)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (p : Γ ⊢[PRAAx] pairedPool (pool F m L u) D m i one B (pairedPrecision B G X R))
    (hR : Γ ⊢[PRAAx] le one R) :
    let W := pool F m L u
    let z := fun A => addressTable W (basisPackets A c k X r o) m i c N k G X r
    Γ ⊢[PRAAx] fits true (z (reflectedPackets W D P c k N G X r)) (z P) (N*c) k one R := by
  dsimp only
  unfold fits fitRow
  ipra_enter [ht,hj] with [hi,hr,hx,stored,p,hR] using [subst_addressTable,subst_basisPackets,
    subst_reflectedPackets,subst_pool,subst_adjust,subst_cell,subst_pairedPool,subst_pairedPrecision,
    subst_stores,subst_segment]
  exact reflected_cell _ _ _ hi hr hx stored p hR ht hj

#print axioms reflected_at
#print axioms reflected_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
