import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalRadicalReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreePrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The Euler step of the pole-corrected principal prefix at a fresh prime, at every sample

Notation. For a level `q`, a cutoff `X` and a rational sample `s = a/b + i(tp - tn)/den` read at
the weight clock `K` and the phase clock `p`:

* `W_q(X) = rawHead X q K p a b tp tn den` is the literal prefix `Σ_{n ≤ X, gcd(n,q)=1} n^(-s)`;
* `w(n) = weightedPhase K p a b tp tn den n` is the sampled `n^(-s)`;
* `R_q(X) = rawCorrected X q K p a b tp tn den A z` is the pole-corrected prefix

      `(A - 1 + z)·W_q(X) + (φ(q)/q)·X·w(X)`

  (`PrincipalTaylorSharedObservation.rawCorrected`; in the evaluator chart `A - 1 + z = s - 1`);
* `u = unitDirichletRow q K p d a b tp tn den = [gcd(d,q)=1]·w(d)` is the sampled `d^(-s)`.

For the exact function `G_q(s) = (s - 1)·L(s, χ₀ mod q)` one has
`G_{qd} = (1 - d^(-s))·G_q` for a prime `d ∤ q`. The corrected prefixes satisfy the same relation
between the cutoffs `d·L` and `L`, with no restriction on the abscissa:

* `corrected_prime_step`: for `q ≥ 1`, a prime `d ∤ q`, `L ≥ 1` and `|A - 1 + z| ≤ C`,

      `|R_{qd}(dL) - (R_q(dL) - u·R_q(L))| ≤ (C·(316·L) + 316·L) / 2^p`,

  provided the weight clock `K` pays the products `w(d)·w(m)`, `m ≤ L`
  (`weightClockFor L p d a b tp tn den 0 ≤ K`).

The proof is the exact partition `W_q(dL) = W_{qd}(dL) + Σ_{m ≤ L} [gcd(dm,q)=1] w(dm)`
(`PrincipalPrimePrefix.partition`), the row products `w(d)·w(m) ≈ w(dm)`
(`PrincipalPrimeFactor.removed_close`, `RawCharacterNamedBaseProduct.raw_product`) and the exact
identity of the boundary terms, which uses `φ(qd)·d = φ(q)·(d - 1)·d` in the form
`(φ(qd)/(qd))·(dL) = (φ(q)/q)·((d-1)·L)` (`mean_prime_step`). The main terms of the three boundary
values cancel: `(d-1)L·w(dL) - dL·w(dL) + u·L·w(L) = L·(u·w(L) - w(dL))`.

* `row_clock_paid`: the clock of the single product `w(d)·w(L)` is paid by the same weight clock.

Not proved here: nothing is assumed beyond the displayed hypotheses. The statement compares raw
prefixes only; the comparison with the stored Taylor tables is in `RHLevelChangeValue`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangePrimeStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (phi_mul_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open ChangedLevelPrimeFactor (rowClock)
open ChangedLevelPrimePrefix (coprime_right)
open ChangedLevelPrimeWeightClock (weightClockFor reserve_pays_row)
open ComplexQuarticVariation (weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalPrimeFactor (removed_close)
open PrincipalPrimePrefix (partition removed)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (boundaryValue mean mean_bounded)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterNamedBaseProduct (raw_product)
open RawExponentTableProgram (totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Exact identities -/

/-- Splitting the difference of two sums. -/
theorem split_identity (a₁ b₁ a₂ b₂ a₃ b₃ u : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a₁ b₁) (qsub (qadd a₂ b₂) (qmul u (qadd a₃ b₃))) ≐
      qadd (qsub a₁ (qsub a₂ (qmul u a₃))) (qsub b₁ (qsub b₂ (qmul u b₃))) := by
  ipra_gauss_eq

/-- The head terms: `(c+z)W' - ((c+z)(W'+r) - u(c+z)V) = (c+z)(uV - r)`. -/
theorem head_identity (c z W' r u V : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qmul c W') (qmul z W'))
        (qsub (qadd (qmul c (qadd W' r)) (qmul z (qadd W' r)))
          (qmul u (qadd (qmul c V) (qmul z V)))) ≐
      qmul (qadd c z) (qsub (qmul u V) r) := by
  ipra_gauss_eq

/-- The boundary terms: `M·eL·x - (M·(1+e)L·x - u·M·L·y) = M·L·(u·y - x)`. -/
theorem boundary_identity (M x y u e L : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (qmul M (radiusPoint (e*L) one)) x)
        (qsub (qmul M (qmul (radiusPoint ((one+e)*L) one) x))
          (qmul u (qmul M (qmul (radiusPoint L one) y)))) ≐
      qmul (qmul M (radiusPoint L one)) (qsub (qmul u y) x) := by
  ipra_gauss_eq using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- The rational one is a left unit under a product. -/
theorem unit_left (w y : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint one one) w) y ≐ qmul w y := by
  ipra_gauss_eq using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-! ### The density of the units at a fresh prime -/

/-- `φ(q·d) = φ(q)·(d - 1)` for a prime `d ∤ q`. -/
theorem totient_prime_step (q d : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d)
    (hnew : Γ ⊢[PRAAx] neg (dvd d q)) :
    Γ ⊢[PRAAx] totientT (q*d) ≐ totientT q*monus d one :=
  (phi_mul_at (Common.pos_of_one_le hq) (prime_eq_succ_pred hd)
    (coprime_right hd (Common.pos_of_one_le hq) hnew)).eqTrans
    (congrMul (.eqRefl _) (phi_prime hd))

/-- `(φ(qd)/(qd))·(d·L) = (φ(q)/q)·((d-1)·L)` for a prime `d ∤ q`. -/
theorem mean_prime_step (q d L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d)
    (hnew : Γ ⊢[PRAAx] neg (dvd d q)) :
    Γ ⊢[PRAAx] qmul (mean (q*d)) (radiusPoint (d*L) one) ≐
      qmul (mean q) (radiusPoint (monus d one*L) one) := by
  let t := totientT q
  let e := monus d one
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd.andE₁
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq hd1
  have m1 : Γ ⊢[PRAAx] mean (q*d) ≐ radiusPoint (t*e) (q*d) :=
    radius_congr (totient_prime_step q d hq hd hnew) (.eqRefl _)
  have prod : Γ ⊢[PRAAx] qmul (radiusPoint (t*e) (q*d)) (radiusPoint (d*L) one) ≐
      radiusPoint ((t*e)*(d*L)) ((q*d)*one) := radius_multiply _ _ _ _ hqd (le_refl one)
  have shape : Γ ⊢[PRAAx] radiusPoint ((t*e)*(d*L)) ((q*d)*one) ≐
      radiusPoint ((t*(e*L))*d) (q*d) := radius_congr (by ipra_ring) (by ipra_ring)
  have cancel : Γ ⊢[PRAAx] radiusPoint ((t*(e*L))*d) (q*d) ≐ radiusPoint (t*(e*L)) q :=
    radius_rescale (t*(e*L)) q d hq hd1
  have split : Γ ⊢[PRAAx] qmul (radiusPoint t q) (radiusPoint (e*L) one) ≐
      radiusPoint (t*(e*L)) q :=
    (radius_multiply t q (e*L) one hq (le_refl one)).eqTrans
      (radius_congr (.eqRefl _) (Common.mul_one_right q))
  exact (qmul_congr m1 (.eqRefl _)).eqTrans
    (prod.eqTrans (shape.eqTrans (cancel.eqTrans split.eqSymm)))

/-! ### The clock of the last product -/

/-- The weight clock of the removed prefix also pays the product `w(d)·w(L)`. -/
theorem row_clock_paid (L p d a b tp tn den K : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hK : Γ ⊢[PRAAx] le (weightClockFor L p d a b tp tn den zero) K) :
    Γ ⊢[PRAAx] le (rowClock p d L a b tp tn den) K := by
  have hpos := Common.pos_of_one_le hL
  have below : Γ ⊢[PRAAx] lt (pred L) L := le_congr hpos (.eqRefl L) (le_refl L)
  have row := reserve_pays_row L p d a b tp tn den zero (pred L) below
  have e : Γ ⊢[PRAAx] rowClock p d (succ (pred L)) a b tp tn den ≐ rowClock p d L a b tp tn den := by
    ipra_congr (rowClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl p, .eqRefl d, hpos.eqSymm, .eqRefl a, .eqRefl b, .eqRefl tp, .eqRefl tn,
        .eqRefl den] using [ChangedLevelPrimeFactor.subst_rowClock]
  exact le_trans (le_congr e (.eqRefl _) row) hK

/-! ### The sampled product at the cutoff -/

/-- `|u·w(L) - w(dL)| ≤ 316/2^p` for `gcd(d, q) = 1`. -/
theorem boundary_product (q d L K p a b tp tn den : PTm n)
    (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hKL : Γ ⊢[PRAAx] le (rowClock p d L a b tp tn den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (unitDirichletRow q K p d a b tp tn den) (weightedPhase K p a b tp tn den L))
      (weightedPhase K p a b tp tn den (d*L)) (num 316) (unit p) := by
  let wd := weightedPhase K p a b tp tn den d
  let y := weightedPhase K p a b tp tn den L
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd.andE₁
  have hp := unit_positive (Γ := Γ) p
  have rp := raw_product p K d L a b tp tn den hd1 hL hb hn hKL
  have sym := distance_symmetric _ _ _ _ hp rp
  have bit : Γ ⊢[PRAAx] unitSample q d ≐ radiusPoint one one :=
    radius_congr (eqb_of_eq (gcd_prime hd hnew)) (.eqRefl one)
  have eu : Γ ⊢[PRAAx] qmul (unitDirichletRow q K p d a b tp tn den) y ≐ qmul wd y :=
    (qmul_congr (qmul_congr bit (.eqRefl wd)) (.eqRefl y)).eqTrans (unit_left wd y)
  exact distance_congr eu.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) sym

/-! ### The Euler step -/

/-- **The Euler step of the pole-corrected prefix at a fresh prime.** See the module
documentation. -/
theorem corrected_prime_step (q d L K p a b tp tn den A z C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hK : Γ ⊢[PRAAx] le (weightClockFor L p d a b tp tn den zero) K) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (d*L) (q*d) K p a b tp tn den A z)
      (qsub (rawCorrected (d*L) q K p a b tp tn den A z)
        (qmul (unitDirichletRow q K p d a b tp tn den) (rawCorrected L q K p a b tp tn den A z)))
      (C*(L*num 316)+(one*L)*num 316) (unit p) := by
  let c := radiusPoint (monus A one) one
  let u := unitDirichletRow q K p d a b tp tn den
  let W' := rawHead (d*L) (q*d) K p a b tp tn den
  let W := rawHead (d*L) q K p a b tp tn den
  let V := rawHead L q K p a b tp tn den
  let r := removed L q d K p a b tp tn den
  let x := weightedPhase K p a b tp tn den (d*L)
  let y := weightedPhase K p a b tp tn den L
  let M := mean q
  let e := monus d one
  let NL := radiusPoint L one
  let Ne := radiusPoint (e*L) one
  let Ne1 := radiusPoint ((one+e)*L) one
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd.andE₁
  have hp := unit_positive (Γ := Γ) p
  have hde : Γ ⊢[PRAAx] d ≐ one+e := eq_add_of_le hd1
  have part : Γ ⊢[PRAAx] W ≐ qadd W' r := partition q d L K p a b tp tn den hq hd
  have rm := removed_close q d L K p a b tp tn den hq hd1 hb hn hK
  have hKL := row_clock_paid L p d a b tp tn den K hL hK
  -- the three corrected prefixes in the shape of the identities
  have eB' : Γ ⊢[PRAAx] boundaryValue (q*d) (d*L) x ≐ qmul (qmul M Ne) x :=
    (qmul_associative (mean (q*d)) (radiusPoint (d*L) one) x).eqSymm.eqTrans
      (qmul_congr (mean_prime_step q d L hq hd hnew) (.eqRefl x))
  have eR' : Γ ⊢[PRAAx] rawCorrected (d*L) (q*d) K p a b tp tn den A z ≐
      qadd (qadd (qmul c W') (qmul z W')) (qmul (qmul M Ne) x) :=
    qadd_congr (.eqRefl (qadd (qmul c W') (qmul z W'))) eB'
  have eR : Γ ⊢[PRAAx] rawCorrected (d*L) q K p a b tp tn den A z ≐
      qadd (qadd (qmul c (qadd W' r)) (qmul z (qadd W' r))) (qmul M (qmul Ne1 x)) :=
    qadd_congr (qadd_congr (qmul_congr (.eqRefl c) part) (qmul_congr (.eqRefl z) part))
      (qmul_congr (.eqRefl M)
        (qmul_congr (radius_congr (congrMul hde (.eqRefl L)) (.eqRefl one)) (.eqRefl x)))
  have eR₀ : Γ ⊢[PRAAx] rawCorrected L q K p a b tp tn den A z ≐
      qadd (qadd (qmul c V) (qmul z V)) (qmul M (qmul NL y)) := .eqRefl _
  have ident : Γ ⊢[PRAAx] qsub (rawCorrected (d*L) (q*d) K p a b tp tn den A z)
        (qsub (rawCorrected (d*L) q K p a b tp tn den A z)
          (qmul u (rawCorrected L q K p a b tp tn den A z))) ≐
      qadd (qmul (qadd c z) (qsub (qmul u V) r)) (qmul (qmul M NL) (qsub (qmul u y) x)) :=
    (qsub_congr eR' (qsub_congr eR (qmul_congr (.eqRefl u) eR₀))).eqTrans
      ((split_identity _ _ _ _ _ _ u).eqTrans
        (qadd_congr (head_identity c z W' r u V) (boundary_identity M x y u e L)))
  -- the two error terms
  have hδ : Γ ⊢[PRAAx] bounded (qsub (qmul u V) r) (L*num 316) (unit p) :=
    distance_symmetric _ _ _ _ hp rm
  have hT₁ : Γ ⊢[PRAAx] bounded (qmul (qadd c z) (qsub (qmul u V) r)) (C*(L*num 316)) (unit p) :=
    bounded_product_one_left hp hC hδ
  have hMN : Γ ⊢[PRAAx] bounded (qmul M NL) (one*L) one :=
    bounded_product_one (mean_bounded q hq) (radius_bounded L one (le_refl one))
  have hε : Γ ⊢[PRAAx] bounded (qsub (qmul u y) x) (num 316) (unit p) :=
    boundary_product q d L K p a b tp tn den hd hnew hL hb hn hKL
  have hT₂ : Γ ⊢[PRAAx] bounded (qmul (qmul M NL) (qsub (qmul u y) x)) ((one*L)*num 316) (unit p) :=
    bounded_product_one_left hp hMN hε
  exact bound_congr ident.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hp hT₁ hT₂)

#print axioms mean_prime_step
#print axioms corrected_prime_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangePrimeStep
