import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ConductorGeneralRadicandEncodedGraphAndLockedRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSplitFamily
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCyclicImage
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.SplittingPrime
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistScale

/-! # Canonical splitting primes, split-family Voronoi tests, cyclic image bounds, and twist charges

Unites five `0`-`GRH` endpoints on the critical path to `OrdinaryQueryRepresentedInputs`:
`SplittingPrime`, `VoronoiSplitFamily`, `VoronoiSplitTests` + `VoronoiGraphCover`,
`VoronoiCyclicImage`, and `NewtonTwistProduct`:

1. **Section 1 (`CanonicalSplittingPrimeAndSplitFamilyTests`)**:
   - `canonicalSplitPrime`, `canonicalSplitQuotient`, `subst_canonicalSplitPrime`,
     `subst_canonicalSplitQuotient`
   - `canonicalSplitPrime_spec`
   - `splitFamily_canonicalSplitAt`
   - `splitFamily_primeZeros_at_canonicalSplitPrime`
   - `splitFamily_primeZeros_of_graphCovers`
   - `Conductor.primeZeros_of_pairLabels_and_covers`

2. **Section 2 (`AutomaticSplittingPrimeCyclicImageAndTwistCharge`)**:
   - `Conductor.dvd_term_mul_succ_of_splitFamily`
   - `dvd_term_mul_zero`
   - `Conductor.dvd_term_mul_dichotomy`
   - `dvd_charge_pow_of_dvd_term`
   - `dvd_charge_of_dvd_term`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBoundedInputs
  (PairLabels capacity readerOp store subst_capacity)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (representative)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi (splitTable)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle (conjugates step)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (charge factor_dvd_charge term)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest
  (splittingPrime splitting_prime subst_splittingPrime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitAt SplitFamily graphTests_of_cover imageScale placeData placeReader
   primeZeros split_family term_of_generator term_of_zero_image)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Foundations.BoundedClasses (graphCovered)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Canonical splitting prime and split-family Voronoi tests
-- ============================================================================

section CanonicalSplittingPrimeAndSplitFamilyTests

/-- Canonical splitting prime `q > capacity A.dim 1` with `q - 1 = h * M`. -/
def canonicalSplitPrime {n : ℕ} (M : PTm n) (A : TraceOrder n) : PTm n :=
  splittingPrime M (capacity A.dim one)

/-- Canonical stride quotient `h := quo (pred (canonicalSplitPrime M A)) M`. -/
def canonicalSplitQuotient {n : ℕ} (M : PTm n) (A : TraceOrder n) : PTm n :=
  quo (pred (canonicalSplitPrime M A)) M

theorem subst_canonicalSplitPrime {n m : ℕ} (σ : Fin n → PTm m) (M : PTm n) (A : TraceOrder n) :
    Syn.subst σ (canonicalSplitPrime M A) =
      splittingPrime (Syn.subst σ M) (capacity (Syn.subst σ A.dim) one) := by
  simp only [canonicalSplitPrime, subst_splittingPrime, subst_capacity, InductTactics.subst_one]

theorem subst_canonicalSplitQuotient {n m : ℕ} (σ : Fin n → PTm m) (M : PTm n) (A : TraceOrder n) :
    Syn.subst σ (canonicalSplitQuotient M A) =
      quo (pred (splittingPrime (Syn.subst σ M) (capacity (Syn.subst σ A.dim) one)))
        (Syn.subst σ M) := by
  simp only [canonicalSplitQuotient, quo, subst_ap2, PTm.subst_pred,
    subst_canonicalSplitPrime]

/-- All five specification properties of `canonicalSplitPrime M A` and
`canonicalSplitQuotient M A` at a generated model point. -/
theorem canonicalSplitPrime_spec {D : PRAModel} {x : D.V} {M : PTm 1}
    (A : TraceOrder 1) (hM1 : le one M ∈ theory D x) :
    let q := canonicalSplitPrime M A
    let h := canonicalSplitQuotient M A
    prime q ∈ theory D x ∧
      lt (capacity A.dim one) q ∈ theory D x ∧
      le one h ∈ theory D x ∧
      (pred q ≐ h * M) ∈ theory D x ∧
      neg (dvd q M) ∈ theory D x := by
  intro q h
  have hspec := of_derivation (ipra_uses [hM1])
    (splitting_prime (capacity A.dim one) (Prf.hyp0 : [le one M] ⊢[PRAAx] le one M))
  exact ⟨ipra_fact [hspec] => hspec.andE₁,
    ipra_fact [hspec] => hspec.andE₂.andE₁,
    ipra_fact [hspec] => hspec.andE₂.andE₂.andE₁,
    ipra_fact [hspec] => hspec.andE₂.andE₂.andE₂.andE₁,
    ipra_fact [hspec] => hspec.andE₂.andE₂.andE₂.andE₂⟩

/-- Instantiate `Voronoi.SplitAt` from any `Voronoi.SplitFamily` at its canonical
splitting prime `canonicalSplitPrime M A` with zero external split-prime hypotheses. -/
theorem splitFamily_canonicalSplitAt {D : PRAModel} {x : D.V} {M : PTm 1}
    {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x M A G) (hM2 : le two M ∈ theory D x) :
    let q := canonicalSplitPrime M A
    let h := canonicalSplitQuotient M A
    SplitAt D x q h M A.E A.a G.T A.dim (splitTable G.F q h M A.dim G.z) G.X
      (capacity A.dim one) := by
  intro q h
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, hbig, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  exact f.split hq hh hlev hbig

/-- Split-prime-free `Voronoi.primeZeros` from a `SplitFamily`, `PairLabels`, and
the graph bounds at `canonicalSplitPrime M A`. -/
theorem splitFamily_primeZeros_at_canonicalSplitPrime
    {D : PRAModel} {x : D.V} {M : PTm 1} {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x M A G) (hM2 : le two M ∈ theory D x)
    {y p k v r t c : PTm 1} {V f_lbl : PTm 2} {g_lbl : PTm 3}
    {L : PTm 1 → PTm 1 → PTm 1 → Prop} (F_v : ZB)
    (labels : PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl g_lbl y L)
    (hp : prime p ∈ theory D x)
    (origin : (inst2 V zero (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ≐
      inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) ∈ theory D x)
    (law : preservesAdd V (readerOp g_lbl)
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ∈ theory D x)
    (period : let w := pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y
      (inst2 V (pw p (succ k)) w ≐ inst2 V zero w) ∈ theory D x)
    (ht : dvd (pw p k) t ∈ theory D x)
    (witness : Foundations.BoundedClasses.graphBound V (pw p (succ k))
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) r t ∈ theory D x)
    (miss : neg (r ≐ inst2 V zero
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)) ∈ theory D x)
    (graphs : Voronoi.graphTests V (placeReader f_lbl) F_v M (pw p (succ k)) v
      (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
        A.E (capacity A.dim one) y)
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ∈ theory D x) :
    primeZeros F_v (canonicalSplitPrime M A) (canonicalSplitQuotient M A) M
      (pw p (succ k)) c v ∈ theory D x :=
  (splitFamily_canonicalSplitAt f hM2).tests c F_v f.reduction labels hp origin law period ht
    witness miss graphs

/-- Split-prime-free `Voronoi.primeZeros` from a `SplitFamily`, `PairLabels`, and
`BoundedClasses.graphCovered` witnesses for both the distinguishing point and every unit
modulo `M`. -/
theorem splitFamily_primeZeros_of_graphCovers
    {D : PRAModel} {x : D.V} {M : PTm 1} {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x M A G) (hM2 : le two M ∈ theory D x)
    {y p k v r t c : PTm 1} {V f_lbl : PTm 2} {g_lbl : PTm 3}
    {L : PTm 1 → PTm 1 → PTm 1 → Prop} (F_v : ZB)
    (labels : PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl g_lbl y L)
    (hp : prime p ∈ theory D x)
    (origin : (inst2 V zero (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ≐
      inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) ∈ theory D x)
    (law : preservesAdd V (readerOp g_lbl)
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ∈ theory D x)
    (period : let w := pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y
      (inst2 V (pw p (succ k)) w ≐ inst2 V zero w) ∈ theory D x)
    (ht : dvd (pw p k) t ∈ theory D x)
    (witness_cov : graphCovered D x V (pw p (succ k))
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) r t)
    (miss : neg (r ≐ inst2 V zero
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)) ∈ theory D x)
    (unit_cov : ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
      graphCovered D x V (pw p (succ k))
        (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)
        (inst2 (placeReader f_lbl) i
          (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
            A.E (capacity A.dim one) y))
        (rem (representative (pw p (succ k)) (F_v.val i v)) (pw p (succ k)))) :
    primeZeros F_v (canonicalSplitPrime M A) (canonicalSplitQuotient M A) M
      (pw p (succ k)) c v ∈ theory D x :=
  splitFamily_primeZeros_at_canonicalSplitPrime f hM2 F_v labels hp origin law period ht
    witness_cov.bound miss (graphTests_of_cover F_v unit_cov)

/-- Conductor-level existence of `(q, h)` with `prime q`, `1 ≤ h`, `pred q ≐ h * M`,
and `Voronoi.primeZeros F_v q h M (pw p (succ k)) c v` from family-level `PairLabels`
and `graphCovered` witnesses. -/
theorem Conductor.primeZeros_of_pairLabels_and_covers
    {D : PRAModel} {x : D.V} {M p k v c : PTm 1} (F_v : ZB)
    (cM : Conductor D x M) (hp : prime p ∈ theory D x)
    (hw : ∀ (A : TraceOrder 1) (G : RowGenerator 1), SplitFamily D x M A G →
      let q := canonicalSplitPrime M A
      let h := canonicalSplitQuotient M A
      ∃ (y r t : PTm 1) (V f_lbl : PTm 2) (g_lbl : PTm 3) (L : PTm 1 → PTm 1 → PTm 1 → Prop),
        PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl g_lbl y L ∧
        (inst2 V zero (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ≐
          inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) ∈ theory D x ∧
        preservesAdd V (readerOp g_lbl)
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ∈ theory D x ∧
        (let w := pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y;
          (inst2 V (pw p (succ k)) w ≐ inst2 V zero w) ∈ theory D x) ∧
        dvd (pw p k) t ∈ theory D x ∧
        graphCovered D x V (pw p (succ k))
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) r t ∧
        neg (r ≐ inst2 V zero
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)) ∈ theory D x ∧
        (∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
          graphCovered D x V (pw p (succ k))
            (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)
            (inst2 (placeReader f_lbl) i
              (placeData q h G.T A.dim A.E (capacity A.dim one) y))
            (rem (representative (pw p (succ k)) (F_v.val i v)) (pw p (succ k))))) :
    ∃ q h : PTm 1, prime q ∈ theory D x ∧ le one h ∈ theory D x ∧
      (pred q ≐ h * M) ∈ theory D x ∧
      primeZeros F_v q h M (pw p (succ k)) c v ∈ theory D x := by
  obtain ⟨A, G, f⟩ := split_family cM
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A
    (ipra_fact [h2 := cM.two_le] => le_trans Common.one_le_two h2)
  obtain ⟨y, r, t, V, f_lbl, g_lbl, L, labels, origin, law, period, ht, wc, miss, uc⟩ := hw A G f
  exact ⟨canonicalSplitPrime M A, canonicalSplitQuotient M A, hq, hh, hlev,
    splitFamily_primeZeros_of_graphCovers f cM.two_le F_v labels hp origin law period ht wc miss uc⟩

end CanonicalSplittingPrimeAndSplitFamilyTests

-- ============================================================================
-- Section 2: Automatic splitting prime for cyclic image and twist charges
-- ============================================================================

section AutomaticSplittingPrimeCyclicImageAndTwistCharge

/-- Split-prime-free prime-power divisibility of `term N e * u` at `pw p (succ k)`
from a `SplitFamily` on `N * pw p (succ k)`, `PairLabels`, and `graphCovered` witnesses. -/
theorem Conductor.dvd_term_mul_succ_of_splitFamily
    {D : PRAModel} {x : D.V} {N e p k : PTm 1} {z u v s b : ZT 1}
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x (N * pw p (succ k)) A G)
    (F_v r_zb t_zb : ZB)
    {y r_pt t_pt w_v : PTm 1} {V f_lbl : PTm 2} {g_lbl : PTm 3}
    {L : PTm 1 → PTm 1 → PTm 1 → Prop}
    (labels : PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl g_lbl y L)
    (origin : (inst2 V zero (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ≐
      inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) ∈ theory D x)
    (law : preservesAdd V (readerOp g_lbl)
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ∈ theory D x)
    (period : let w := pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y
      (inst2 V (pw p (succ k)) w ≐ inst2 V zero w) ∈ theory D x)
    (ht : dvd (pw p k) t_pt ∈ theory D x)
    (witness_cov : graphCovered D x V (pw p (succ k))
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) r_pt t_pt)
    (miss : neg (r_pt ≐ inst2 V zero
      (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)) ∈ theory D x)
    (unit_cov : let M := N * pw p (succ k)
      ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
        graphCovered D x V (pw p (succ k))
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)
          (inst2 (placeReader f_lbl) i
            (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
              A.E (capacity A.dim one) y))
          (rem (representative (pw p (succ k)) (F_v.val i w_v)) (pw p (succ k))))
    (conj : conjugates F_v r_zb t_zb N (pw p (succ k)) e w_v ∈ theory D x)
    (atOne : dvd (pw p (succ k))
      (zabs (F_v.val one w_v - ZT.ofNat (imageScale N p e) * s)) ∈ theory D x)
    (atNeg : dvd (pw p (succ k))
      (zabs (F_v.val (monus (N * pw p (succ k)) one) w_v + F_v.val one w_v)) ∈ theory D x)
    (gen : dvd (pw p (succ k))
      (zabs (ZT.ofNat (imageScale N p e) * z - b * (ZT.ofNat (imageScale N p e) * s))) ∈ theory D x)
    (prod : step (pw p (succ k)) one z u v ∈ theory D x)
    (odd : dvd (pw p (succ k)) (zabs (v + u)) ∈ theory D x) :
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * u)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := splitFamily_primeZeros_of_graphCovers (c := multiplier N p) f hM2 F_v labels
    hp origin law period ht witness_cov miss unit_cov
  ipra_derive [large, he, hp, hq, hh, hlev, conj, atOne, atNeg, htests, gen, prod, odd]
  exact term_of_generator F_v r_zb t_zb w_v (succ k) large he hp hq hh hlev conj atOne atNeg htests
    gen prod odd

/-- Trivial `k = 0` base case for prime-power divisibility of `term N e * u`. -/
theorem dvd_term_mul_zero {n : ℕ} {Γ : List (Fm PTm n)} (N e p : PTm n) (u : ZT n) :
    Γ ⊢[PRAAx] dvd (pw p zero) (zabs (ZT.ofNat (term N e) * u)) :=
  dvd_congr_left (pw_zero p).eqSymm (dvd_of_multiple (one_mul _).eqSymm)

/-- Split-prime-free dichotomy for `pw p (succ k) ∣ zabs (term N e * u)`:
either the scaled image vanishes modulo `pw p (succ k)` (requiring no split prime or
`SplitFamily`), or a cyclic generator with `PairLabels` and `graphCovered` witnesses on
a `SplitFamily` for `N * pw p (succ k)` supplies the canonical splitting prime internally. -/
theorem Conductor.dvd_term_mul_dichotomy
    {D : PRAModel} {x : D.V} {N e p k : PTm 1} {z u v : ZT 1}
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (prod : step (pw p (succ k)) one z u v ∈ theory D x)
    (odd : dvd (pw p (succ k)) (zabs (v + u)) ∈ theory D x)
    (hcase :
      dvd (pw p (succ k)) (zabs (ZT.ofNat (imageScale N p e) * z)) ∈ theory D x ∨
      ∃ (A : TraceOrder 1) (G : RowGenerator 1) (F_v r_zb t_zb : ZB)
        (s b : ZT 1) (y r_pt t_pt w_v : PTm 1) (V f_lbl : PTm 2) (g_lbl : PTm 3)
        (L : PTm 1 → PTm 1 → PTm 1 → Prop),
        SplitFamily D x (N * pw p (succ k)) A G ∧
        PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl g_lbl y L ∧
        (inst2 V zero (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ≐
          inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) ∈ theory D x ∧
        preservesAdd V (readerOp g_lbl)
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) ∈ theory D x ∧
        (let w := pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y;
          (inst2 V (pw p (succ k)) w ≐ inst2 V zero w) ∈ theory D x) ∧
        dvd (pw p k) t_pt ∈ theory D x ∧
        graphCovered D x V (pw p (succ k))
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y) r_pt t_pt ∧
        neg (r_pt ≐ inst2 V zero
          (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)) ∈ theory D x ∧
        (let M := N * pw p (succ k)
          ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
            graphCovered D x V (pw p (succ k))
              (pairT (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) y) y)
              (inst2 (placeReader f_lbl) i
                (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
                  A.E (capacity A.dim one) y))
              (rem (representative (pw p (succ k)) (F_v.val i w_v)) (pw p (succ k)))) ∧
        conjugates F_v r_zb t_zb N (pw p (succ k)) e w_v ∈ theory D x ∧
        dvd (pw p (succ k))
          (zabs (F_v.val one w_v - ZT.ofNat (imageScale N p e) * s)) ∈ theory D x ∧
        dvd (pw p (succ k))
          (zabs (F_v.val (monus (N * pw p (succ k)) one) w_v + F_v.val one w_v)) ∈ theory D x ∧
        dvd (pw p (succ k))
          (zabs (ZT.ofNat (imageScale N p e) * z - b * (ZT.ofNat (imageScale N p e) * s))) ∈ theory D x) :
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * u)) ∈ theory D x := by
  rcases hcase with hzero |
    ⟨A, G, F_v, r_zb, t_zb, s, b, y, r_pt, t_pt, w_v, V, f_lbl, g_lbl, L,
     f, labels, origin, law, period, ht, wc, miss, uc, conj, atOne, atNeg, gen⟩
  · have hm : le one (pw p (succ k)) ∈ theory D x :=
      ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
    ipra_derive [hm, hzero, prod, odd]
    exact term_of_zero_image N p e hm hzero prod odd
  · exact cN.dvd_term_mul_succ_of_splitFamily large he hp f F_v r_zb t_zb labels origin law
      period ht wc miss uc conj atOne atNeg gen prod odd

/-- Powered divisibility transfer from `term N e` to `charge N t`. -/
theorem dvd_charge_pow_of_dvd_term {n : ℕ} {Γ : List (Fm PTm n)} {N e t m : PTm n}
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hdvd : Γ ⊢[PRAAx] dvd m (term N e)) :
    Γ ⊢[PRAAx] dvd (pw m (pw (N + t + num 3) (num 20))) (charge N t) :=
  dvd_trans_all (Common.pw_dvd_of_dvd (pw (N + t + num 3) (num 20)) hdvd)
    (factor_dvd_charge N he het)

/-- Direct divisibility transfer from `term N e` to `charge N t`. -/
theorem dvd_charge_of_dvd_term {n : ℕ} {Γ : List (Fm PTm n)} {N e t m : PTm n}
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (hdvd : Γ ⊢[PRAAx] dvd m (term N e)) :
    Γ ⊢[PRAAx] dvd m (charge N t) := by
  let K := pw (N + t + num 3) (num 20)
  have hbase1 : Γ ⊢[PRAAx] le one (N + t + num 3) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3)) (le_add_left (num 3) (N + t))
  have hK1 : Γ ⊢[PRAAx] le one K := pw_one_le hbase1 (num 20)
  have hKpos : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK1
  have hm_pow : Γ ⊢[PRAAx] dvd m (pw m K) :=
    dvd_of_multiple (k := pw m (pred K))
      ((congrAp2 powF hKpos (.eqRefl m)).eqTrans
        ((pw_succ m (pred K)).eqTrans (mul_comm (pw m (pred K)) m)))
  exact dvd_trans_all hm_pow (dvd_charge_pow_of_dvd_term he het hdvd)

end AutomaticSplittingPrimeCyclicImageAndTwistCharge

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
