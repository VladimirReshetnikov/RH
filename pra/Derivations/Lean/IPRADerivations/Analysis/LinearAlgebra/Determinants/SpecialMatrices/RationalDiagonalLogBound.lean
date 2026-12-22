import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Signed logarithmic estimates for a rational diagonal determinant

Use the exact sum of the entry prices first. A scaled ceiling allowing one
extra unit per entry follows by weakening that sum once. The same exact
price also bounds the normalized numerator and denominator. Raising the
determinant to an arbitrary natural power multiplies this price by the
exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalDiagonalLogBound

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_power)
open RationalArithmetic (multiply)
open RationalDiagonalBounds (capProduct factorCaps factor_cap finite_cap determinant_cap
  product_nonzero determinant_nonzero)
open RationalDiagonalMatrix (diagonal diagonalProduct nonzeroEntries factorBody factor_body_at)
open RationalGaussianEmbedding (embed exact_bound)
open RationalLogarithmRate (under top bottom fits under_product_sum change_scale under_weaken)
open RationalPrimeValuation (nonzero nonzero_multiply nonzero_power)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorPrices (r : ZB) (U V y D m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  under (entry (Syn.shift U) (var 0)) (entry (Syn.shift V) (var 0)) (Syn.shift D)
    (r.val (var 0) (Syn.shift y)))
ipra_subst factorPrices [ZB.subst_val]

def prefixPrice (r : ZB) (y K m : PTm n) := ZT.ofNat K*r.sum m y+ZT.ofNat m
ipra_subst prefixPrice [ZB.subst_sum]

def priced (r : ZB) (U V y D K m : PTm n) :=
  let b := prefixPrice r y K m
  le (capProduct U m*bottom (K*D) b) (top (K*D) b*capProduct V m)
ipra_subst priced

theorem under_of_factors (r : ZB) (U V y D m : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D (r.sum m y) := by
  apply under_product_sum factorBody factorBody r U V y m D hd
  simpa only [factor_body_at, factorPrices] using hr

theorem priced_of_factors (r : ZB) (U V y D K m : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] priced r U V y D K m := by
  have h := Common.one_le_mul _ _ hk hd
  unfold priced prefixPrice
  apply fits _ _ _ _ h
  refine under_weaken (a := ZT.ofNat K*r.sum m y) h ?_ (by ipra_zle 𝔞 m)
  exact change_scale hd h (under_of_factors r U V y D m hd hr) (ZT.derive (by ipra_close))

theorem absolute_cap (q : PTm n) :
    Γ ⊢[PRAAx] bounded (embed q) (zabs (numeratorOf q)) (denominatorOf q) :=
  exact_bound (RationalArgmin.denominator_positive q) (represents_self q)

theorem absolute_under (q U V D : PTm n) (b : ZT n)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D b) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D b :=
  RationalLogarithmRate.rational_under q U V D b hq cap rate

theorem rational_of_factor_prices (b : ZB) (q U V y m D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m) :
    let Q := determinant (diagonal q m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ bounded (embed Q) (capProduct U m) (capProduct V m) ⋏
      under (capProduct U m) (capProduct V m) D (b.sum m y) := by
  intro Q
  exact .andI (determinant_nonzero q m hs)
    (.andI (determinant_cap _ _ _ _ caps) (under_of_factors _ _ _ _ _ _ hd rates))

theorem absolute_of_factor_prices (b : ZB) (q U V y m D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m) :
    let Q := determinant (diagonal q m) m
    let X := zabs (numeratorOf Q)
    let Y := denominatorOf Q
    Γ ⊢[PRAAx] nonzero Q ⋏ bounded (embed Q) X Y ⋏ under X Y D (b.sum m y) := by
  intro Q X Y
  have h := rational_of_factor_prices _ _ _ _ _ _ _ hd hs caps rates
  exact .andI h.andE₁ (.andI (absolute_cap Q)
    (absolute_under _ _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂))

def logBound (q S D : PTm n) (a : ZT n) :=
  under (zabs (numeratorOf (power q S))) (denominatorOf (power q S)) D a

variable {Δ : List (Fm PTm n)}

theorem log_of_cap (q S U V D : PTm n) (a : ZT n)
    (hd : Δ ⊢[PRAAx] le one D) (hq : Δ ⊢[PRAAx] nonzero q)
    (cap : Δ ⊢[PRAAx] bounded (embed q) U V) (rate : Δ ⊢[PRAAx] under U V D a) :
    Δ ⊢[PRAAx] logBound q S D (ZT.ofNat S*a) :=
  RationalLogarithmRate.rational_under (power q S) (pw U S) (pw V S) D _ (nonzero_power S hq)
    (bound_congr (power_embedding q S).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_power (embed q) U V S rate.andE₁.andE₂ cap))
    (RationalLogarithmRate.power S hd rate)

theorem log_of_factors (q z S U V X Y D : PTm n) (a b : ZT n)
    (hd : Δ ⊢[PRAAx] le one D) (hq : Δ ⊢[PRAAx] nonzero q) (hz : Δ ⊢[PRAAx] nonzero z)
    (cq : Δ ⊢[PRAAx] bounded (embed q) U V) (cz : Δ ⊢[PRAAx] bounded (embed z) X Y)
    (pq : Δ ⊢[PRAAx] under U V D a) (pz : Δ ⊢[PRAAx] under X Y D b) :
    Δ ⊢[PRAAx] logBound (multiply q z) S D (ZT.ofNat S*(a+b)) :=
  log_of_cap _ _ _ _ _ _ hd (nonzero_multiply hq hz)
    (factor_cap q z U V X Y pq.andE₁.andE₂ pz.andE₁.andE₂ cq cz)
    (RationalLogarithmRate.product hd pq pz)

theorem replicated_log_of_cap (q U V D J P h : PTm n) (arch : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] nonzero q)
    (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D (ZT.ofNat h*arch)) :
    Γ ⊢[PRAAx] logBound q (J*P) D (ZT.ofNat (J*P*h)*arch) := by
  have e := log_of_cap q (J*P) U V D _ hd hq cap rate
  refine under_weaken hd e ?_
  ipra_zle 0

theorem log_of_list (S U V m k D : PTm n) (a : ZT n)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m)
    (rate : Δ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D a) :
    Δ ⊢[PRAAx] logBound (diagonalProduct S m) k D (ZT.ofNat k*a) :=
  log_of_cap _ _ _ _ _ _ hd (product_nonzero S m hs)
    (finite_cap S U V m caps).andE₂ rate

theorem log_of_diagonal (S U V m k D : PTm n) (a : ZT n)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m)
    (rate : Δ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D a) :
    Δ ⊢[PRAAx] logBound (determinant (diagonal S m) m) k D (ZT.ofNat k*a) :=
  log_of_cap _ _ _ _ _ _ hd (determinant_nonzero S m hs)
    (determinant_cap S U V m caps) rate

theorem log_of_factor_prices (r : ZB) (S U V y m k D : PTm n)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m) (hr : Δ ⊢[PRAAx] factorPrices r U V y D m) :
    Δ ⊢[PRAAx] logBound (determinant (diagonal S m) m) k D (ZT.ofNat k*r.sum m y) :=
  log_of_diagonal _ _ _ _ _ _ _ hd hs caps (under_of_factors _ _ _ _ _ _ hd hr)

#print axioms log_of_cap
#print axioms log_of_factors
#print axioms replicated_log_of_cap
#print axioms log_of_list
#print axioms log_of_diagonal
#print axioms log_of_factor_prices
#print axioms under_of_factors
#print axioms priced_of_factors
#print axioms absolute_cap
#print axioms absolute_under
#print axioms rational_of_factor_prices
#print axioms absolute_of_factor_prices

end LeanProofs.IPRA.Analysis.RationalDiagonalLogBound
