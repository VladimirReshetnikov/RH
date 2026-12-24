import IPRADerivations.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.WeightedReciprocalWindowCriteria

/-!
# Exact Factorial-LCM-Window Decomposition and Primorial Layer `RiemannIPRA.RH` Endpoints

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/`
(zero `GRH/` file imports), uniting Wave 26 (`ReciprocalWindowPrimorialLayersRH`)
and Wave 27 (`WeightedReciprocalWindowCriteria`) with `FactorialLcm`:

1. **Exact Prime Valuations of Unweighted Projected Products**:
   - `projectedProduct_unitWeight_eq_PE`, `projectedProduct_unitWeight_pos`
   - `val_projectedProduct_unitWeight`, `val_projectedProduct_unitWeight_le`,
     `val_projectedProduct_unitWeight_gt`

2. **Exact Primorial-Layer Identity for `Q_prime(X, Y)`**:
   - `priLayerBody`, `primorialLayers`, `pri_layer_at`
   - `weightedPrimeBase_unit_prod_eq_pri`
   - `unweighted_prime_window_eq_primorial_layers`:
     `Q_prime(unitWeight, X, Y, 0) = ∏_{t < Y ∸ X} pri(⌊XY / (X + t + 1)⌋)`

3. **Global Exact Factorial-LCM-Window Factorization (all primes `q`, no smoothness restriction)**:
   - `lcmLayersBody`, `lcmLayersProduct`, `lcmLayersProduct_pos`, `val_lcmLayersProduct`
   - `excess_zero_of_gt_cutoff`: for `Y < q` and `1 ≤ X`, `excess q (X * Y) X (X * Y) = 0`
   - `val_lcmLayersProduct_gt_eq_fact`: for `Y < q` and `1 ≤ X`,
     `val q (lcmLayersProduct (X * Y) X) = val q ((X * Y)!)`
   - `exact_factorial_lcm_window_decomposition`: for `1 ≤ X ≤ Y`,
     `(X * Y)! = lcmLayersProduct (X * Y) X * Q_full(X, Y) * E_tail(X, Y)`
     where `Q_full(X, Y) = Q_prime(X, Y) * Q_higher(X, Y)` and
     `E_tail(X, Y) = projectedProduct unitWeight excessOnlyProfile X Y 0`.
   - `exact_factorial_prime_split`:
     `(X * Y)! = lcmLayersProduct (X * Y) X * primorialLayers X Y * Q_higher(X, Y) * E_tail(X, Y)`.

4. **Binary Logarithm Sandwich & `RiemannIPRA.RH` Endpoint**:
   - `blog_fact_dyadic_sandwich`: two-sided `blog` sandwich for the 4-factor
     exact decomposition `(X * Y)! = L · Q_prime · Q_higher · E_tail`.
   - `rh_of_dyadic_factorial_lcm_layers_bounds`: reduces
     `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH` on `largeRootRange` to
     dyadic bounds on `blog((X · 2X)!)`, `blog(lcmLayersProduct (X · 2X) X)`,
     `blog(Q_higher(X, 2X))`, and `blog(E_tail(X, 2X))` at `X = rhCutoff`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH

open_ipra exports
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd absd_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 isP_of_prime prime_of_isP subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (f_zero subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm
  (PE PE_pos val_PE inst2_XE dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcmu lcmu_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLcm (layers excess excess_at layers_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimorialUpper (pri pri_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
  (width higher projectedProduct projected_row_at projected_positive
   windowProfile correctionProfile excessOnlyProfile layersOnlyProfile
   primeOnlyProfile higherOnlyProfile
   window_profile_at excess_only_profile_at layers_only_profile_at
   prime_only_profile_at higher_only_profile_at
   weighted_correction_split weighted_window_split
   weightedPrimeBase weightedPrimeLayers weighted_prime_base_at weighted_prime_product_layers
   layer layer_at factorial_higher)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (logCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH (rhCutoff rhRoot largeRootRange)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.DyadicWindowPrimorialAndBandEquivalenceRH
  (blog_add_le_blog_mul blog_mul_le_blog_add_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ReciprocalWindowPrimorialLayersRH
  (unitWeight inst2_unitWeight inst2_shiftedPriBody pri_eq_shifted_prod rh_of_unweighted_dyadic_window_sandwich)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pos_of_one_le' {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le h

private theorem one_le_of_pos' {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl one) h.eqSymm (Common.one_le_succ (pred a))

private theorem pos_mul' {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  Combinatorics.Binomial.pos_mul ha hb

-- ============================================================================
-- Section 1: Exact prime valuations of unweighted projected products
-- ============================================================================

/-- Unweighted `projectedProduct unitWeight e X Y zero` equals `BinomialLcm.PE` up to `Y + 1`. -/
theorem projectedProduct_unitWeight_eq_PE (e : PTm 2) (X Y : PTm n) :
    Γ ⊢[PRAAx] projectedProduct unitWeight e X Y zero ≐
      ap2 (prodF (PE e)) (succ Y) (pairT X Y) := by
  let t := pairT X Y
  have hzero : Γ ⊢[PRAAx] inst2 (PE e) zero t ≐ one := by
    have hpe : Γ ⊢[PRAAx] inst2 (PE e) zero t ≐ pw zero (isP zero * inst2 e zero t) := by
      ipra_eval [PE, pw, subst_isP, subst_inst2]
    exact hpe.eqTrans ((congrAp2 powF (mul_eq_zero_of_left Mobius.isP_zero) (.eqRefl zero)).eqTrans (pw_zero zero))
  have hstart : Γ ⊢[PRAAx] ap2 (prodF (PE e)) (succ Y) t ≐
      ap2 (prodF (offB (PE e))) Y (pairT one t) := by
    have hsplit : Γ ⊢[PRAAx] ap2 (prodF (PE e)) (succ Y) t ≐
        ap2 (prodF (PE e)) one t * ap2 (prodF (offB (PE e))) Y (pairT one t) :=
      prod_split_of_eq (PE e) (x := t) ((succ_eq_add_one Y).eqTrans (add_comm Y one))
    have h1 := (prod_succ' (PE e) zero t).eqTrans ((congrMul (prod_zero _ t) hzero).eqTrans (one_mul one))
    exact hsplit.eqTrans ((congrMul h1 (.eqRefl _)).eqTrans (one_mul _))
  refine Prf.eqTrans ?_ hstart.eqSymm
  unfold projectedProduct
  dsimp only [t]
  ipra_prod_congr [_hi] using [subst_pairT, one]
  ipra_scope i _ Δ shifting [X, Y]
  let t' := pairT X' Y'
  have hidx : Δ ⊢[PRAAx] one + i ≐ succ i :=
    (add_comm one i).eqTrans (succ_eq_add_one i).eqSymm
  have hl := projected_row_at (Γ := Δ) unitWeight e i zero t'
  rw [inst2_unitWeight] at hl
  have hpe : Δ ⊢[PRAAx] inst2 (PE e) (succ i) t' ≐
      pw (succ i) (isP (succ i) * inst2 e (succ i) t') := by
    ipra_eval [PE, pw, subst_isP, subst_inst2]
  have hr := (inst2_offB_pair (PE e) i one t').eqTrans
    ((congrInst2 (PE e) hidx (.eqRefl t')).eqTrans hpe)
  exact hl.eqTrans ((congrAp2 powF (congrMul (.eqRefl _) (one_mul _)) (.eqRefl (succ i))).eqTrans hr.eqSymm)

/-- Every unweighted projected product is positive. -/
theorem projectedProduct_unitWeight_pos (e : PTm 2) (X Y : PTm n) :
    Γ ⊢[PRAAx] projectedProduct unitWeight e X Y zero ≐
      succ (pred (projectedProduct unitWeight e X Y zero)) :=
  pos_of_one_le' (projected_positive unitWeight e X Y zero)

/-- Exact prime valuation of any unweighted projected product for any prime `q`. -/
theorem val_projectedProduct_unitWeight (e : PTm 2) (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (projectedProduct unitWeight e X Y zero) ≐
      inst2 e q (pairT X Y) * sg (monus (succ Y) q) := by
  refine (congrVal (.eqRefl q) (projectedProduct_unitWeight_eq_PE e X Y)).eqTrans ?_
  refine (val_PE hq e (succ Y) (pairT X Y)).eqTrans ?_
  have hxe : Γ ⊢[PRAAx] inst2 (BinomialLcm.XE e) q (pairT X Y) ≐ inst2 e q (pairT X Y) := by
    rw [inst2_XE]
    exact (congrMul (isP_of_prime hq) (.eqRefl _)).eqTrans (one_mul _)
  exact congrMul hxe (.eqRefl _)

/-- For a prime `q ≤ Y`, the valuation of `projectedProduct unitWeight e X Y 0` is `e(q, (X, Y))`. -/
theorem val_projectedProduct_unitWeight_le (e : PTm 2) (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hqY : Γ ⊢[PRAAx] le q Y) :
    Γ ⊢[PRAAx] val q (projectedProduct unitWeight e X Y zero) ≐ inst2 e q (pairT X Y) := by
  have hsg : Γ ⊢[PRAAx] sg (monus (succ Y) q) ≐ one :=
    Totatives.sg_lt (Order.lt_succ_of_le hqY)
  exact (val_projectedProduct_unitWeight e X Y q hq).eqTrans
    ((congrMul (.eqRefl _) hsg).eqTrans (Common.mul_one_right _))

/-- For a prime `q > Y`, the valuation of `projectedProduct unitWeight e X Y 0` is `0`. -/
theorem val_projectedProduct_unitWeight_gt (e : PTm 2) (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hYq : Γ ⊢[PRAAx] lt Y q) :
    Γ ⊢[PRAAx] val q (projectedProduct unitWeight e X Y zero) ≐ zero := by
  have hsg : Γ ⊢[PRAAx] sg (monus (succ Y) q) ≐ zero :=
    Totatives.sg_le hYq
  exact (val_projectedProduct_unitWeight e X Y q hq).eqTrans
    ((congrMul (.eqRefl _) hsg).eqTrans (mul_zero _))

-- ============================================================================
-- Section 2: Exact primorial-layer identity for `Q_prime(X, Y)`
-- ============================================================================

/-- Layer factor `pri(⌊XY / (X + t + 1)⌋)` in the primorial layer product. -/
def priLayerBody : PTm 2 :=
  pri (quo (fstT (var 1) * sndT (var 1)) (succ (fstT (var 1) + var 0)))

/-- Primorial layer product `∏_{t < Y ∸ X} pri(⌊XY / (X + t + 1)⌋)`. -/
def primorialLayers (X Y : PTm n) : PTm n :=
  ap2 (prodF priLayerBody) (monus Y X) (pairT X Y)

theorem pri_layer_at (X Y t : PTm n) :
    Γ ⊢[PRAAx] inst2 priLayerBody t (pairT X Y) ≐ pri (quo (X * Y) (succ (X + t))) := by
  ipra_eval! [priLayerBody, quo, pri]

/-- For unit weights, the prefix product of `weightedPrimeBase unitWeight` through `N` is `pri N`. -/
theorem weightedPrimeBase_unit_prod_eq_pri (N : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (weightedPrimeBase unitWeight)) (succ N) zero ≐ pri N := by
  have hzero : Γ ⊢[PRAAx] inst2 (weightedPrimeBase unitWeight) zero zero ≐ one :=
    (weighted_prime_base_at unitWeight zero zero).eqTrans
      ((congrAp2 powF (mul_eq_zero_of_left Mobius.isP_zero) (.eqRefl zero)).eqTrans (pw_zero zero))
  have hsplit : Γ ⊢[PRAAx] ap2 (prodF (weightedPrimeBase unitWeight)) (succ N) zero ≐
      ap2 (prodF (weightedPrimeBase unitWeight)) one zero *
        ap2 (prodF (offB (weightedPrimeBase unitWeight))) N (pairT one zero) :=
    prod_split_of_eq (weightedPrimeBase unitWeight) (x := zero)
      ((succ_eq_add_one N).eqTrans (add_comm N one))
  have h1 := (prod_succ' (weightedPrimeBase unitWeight) zero zero).eqTrans
    ((congrMul (prod_zero _ zero) hzero).eqTrans (one_mul one))
  refine (hsplit.eqTrans ((congrMul h1 (.eqRefl _)).eqTrans (one_mul _))).eqTrans ?_
  refine Prf.eqTrans ?_ (pri_eq_shifted_prod N).eqSymm
  ipra_prod_congr [_hi] using [one]
  ipra_scope i _ Δ
  have hidx : Δ ⊢[PRAAx] one + i ≐ succ i :=
    (add_comm one i).eqTrans (succ_eq_add_one i).eqSymm
  refine (inst2_offB_pair (weightedPrimeBase unitWeight) i one zero).eqTrans ?_
  refine (congrInst2 (weightedPrimeBase unitWeight) hidx (.eqRefl zero)).eqTrans ?_
  refine (weighted_prime_base_at unitWeight (succ i) zero).eqTrans ?_
  rw [inst2_unitWeight, inst2_shiftedPriBody]
  exact .eqRefl _

/-- Exact primorial-layer identity:
`Q_prime(unitWeight, X, Y, 0) = ∏_{t < Y ∸ X} pri(⌊XY / (X + t + 1)⌋)` for `1 ≤ X ≤ Y`. -/
theorem unweighted_prime_window_eq_primorial_layers (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] projectedProduct unitWeight primeOnlyProfile X Y zero ≐ primorialLayers X Y := by
  refine (weighted_prime_product_layers unitWeight X Y zero hx hxy).eqTrans ?_
  unfold weightedPrimeLayers primorialLayers
  ipra_prod_congr [_ht] using [subst_pairT]
  ipra_scope t _ Δ shifting [X, Y]
  exact (layer_at (weightedPrimeBase unitWeight) X' Y' t zero).eqTrans
    ((weightedPrimeBase_unit_prod_eq_pri (quo (X' * Y') (succ (X' + t)))).eqTrans
      (pri_layer_at X' Y' t).eqSymm)

-- ============================================================================
-- Section 3: Global exact factorial-LCM-window decomposition (all primes q)
-- ============================================================================

/-- Layer factor `lcm(1, …, ⌊D / (r + 1)⌋)`. -/
def lcmLayersBody : PTm 2 :=
  lcmu (quo (var 1) (succ (var 0)))

/-- Product of initial LCM layers `∏_{r < m} lcm(1, …, ⌊D / (r + 1)⌋)`. -/
def lcmLayersProduct (D m : PTm n) : PTm n :=
  ap2 (prodF lcmLayersBody) m D

ipra_subst lcmLayersProduct

theorem lcmLayersBody_at (D r : PTm n) :
    Γ ⊢[PRAAx] inst2 lcmLayersBody r D ≐ lcmu (quo D (succ r)) := by
  ipra_eval! [lcmLayersBody, lcmu, quo]

theorem lcmLayersProduct_pos (D m : PTm n) :
    Γ ⊢[PRAAx] lcmLayersProduct D m ≐ succ (pred (lcmLayersProduct D m)) := by
  ipra_induct m using [subst_lcmLayersProduct]
  · have h0 : Γ ⊢[PRAAx] lcmLayersProduct D zero ≐ one := prod_zero lcmLayersBody D
    exact h0.eqTrans (Common.one_pos.eqTrans (congrSucc (congrPred h0.eqSymm)))
  · ipra_step [ih] using [subst_lcmLayersProduct]
    ipra_scope r _ Δ shifting [D]
    have hs : Δ ⊢[PRAAx] lcmLayersProduct D' (succ r) ≐
        lcmLayersProduct D' r * lcmu (quo D' (succ r)) :=
      (prod_succ' lcmLayersBody r D').eqTrans (congrMul (.eqRefl _) (lcmLayersBody_at D' r))
    have hp := pos_mul' ih (lcmu_pos (quo D' (succ r)))
    exact hs.eqTrans (hp.eqTrans (congrSucc (congrPred hs.eqSymm)))

/-- Exact prime valuation of `lcmLayersProduct D m`: `v_q(∏_{r < m} lcmu(⌊D/(r+1)⌋)) = layers q D m`. -/
theorem val_lcmLayersProduct (D m q : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] val q (lcmLayersProduct D m) ≐ layers q D m := by
  ipra_induct m using [subst_lcmLayersProduct, subst_val, FactorialLcm.subst_layers]
  · exact (congrVal (.eqRefl q) (prod_zero lcmLayersBody D)).eqTrans
      ((ValuationMul.val_one hq.andE₁).eqTrans (sum_zero _ _).eqSymm)
  · ipra_step [ih] using [subst_lcmLayersProduct, subst_val, FactorialLcm.subst_layers]
    ipra_scope r _ Δ shifting [D, q]
    have hq' : Δ ⊢[PRAAx] prime q' := (Fermat.prime_shift hq).wk
    have hs : Δ ⊢[PRAAx] lcmLayersProduct D' (succ r) ≐
        lcmLayersProduct D' r * lcmu (quo D' (succ r)) :=
      (prod_succ' lcmLayersBody r D').eqTrans (congrMul (.eqRefl _) (lcmLayersBody_at D' r))
    exact (congrVal (.eqRefl q') hs).eqTrans
      ((ValuationMul.val_mul hq' (lcmLayersProduct_pos D' r) (lcmu_pos _)).eqTrans
        ((congrAdd ih (.eqRefl _)).eqTrans (layers_succ q' D' r).eqSymm))

/-- For `Y < q` and `1 ≤ X`, every excess term `⌊XY / q^{i+1}⌋ ∸ X` vanishes. -/
theorem excess_zero_of_gt_cutoff (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (_hx : Γ ⊢[PRAAx] le one X) (hYq : Γ ⊢[PRAAx] lt Y q) :
    Γ ⊢[PRAAx] excess q (X * Y) X (X * Y) ≐ zero := by
  refine sum_zero_of_bounded FactorialLcm.excessBody (pairT (pairT q (X * Y)) X) (X * Y) ?_
  ipra_enter [_hi] with [hq, hYq] using [subst_pairT]
  ipra_scope i _ Δ shifting [X, Y, q]
  have hq1' := le_trans Common.one_le_two hq.andE₁
  have hpow_ge_q : Δ ⊢[PRAAx] le q' (pw q' (succ i)) :=
    le_congr (pw_one q') (.eqRefl _) (pw_le_pw_exp hq1' (Common.one_le_succ i))
  have hpow_pos : Δ ⊢[PRAAx] pw q' (succ i) ≐ succ (pred (pw q' (succ i))) :=
    pos_of_one_le' (pw_one_le hq1' (succ i))
  have hYq_pow : Δ ⊢[PRAAx] le Y' (pw q' (succ i)) :=
    le_trans (le_of_lt hYq) hpow_ge_q
  have hXY_le : Δ ⊢[PRAAx] le (X' * Y') (pw q' (succ i) * X') :=
    le_congr (.eqRefl _) (mul_comm X' (pw q' (succ i))) (mul_le_mul_left X' hYq_pow)
  have hq_le_X : Δ ⊢[PRAAx] le (quo (X' * Y') (pw q' (succ i))) X' :=
    Common.mul_cancel_le (pw_one_le hq1' (succ i))
      (le_trans (Division.mul_quo_le hpow_pos) hXY_le)
  exact (excess_at q' (X' * Y') X' i).eqTrans hq_le_X

/-- For every prime `q > Y`, `lcmLayersProduct (X * Y) X` captures the entire valuation of `(X * Y)!`. -/
theorem val_lcmLayersProduct_gt_eq_fact (X Y q : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hx : Γ ⊢[PRAAx] le one X) (hYq : Γ ⊢[PRAAx] lt Y q) :
    Γ ⊢[PRAAx] val q (lcmLayersProduct (X * Y) X) ≐ val q (fact (X * Y)) := by
  have hlay := val_lcmLayersProduct (X * Y) X q hq
  have hfac := FactorialLcm.factorial q (X * Y) X hq
  have hex := excess_zero_of_gt_cutoff X Y q hq hx hYq
  exact hlay.eqTrans (((add_zero _).eqSymm).eqTrans ((congrAdd (.eqRefl _) hex.eqSymm).eqTrans hfac))

/-- **Global exact factorial-LCM-window decomposition** (holds for ALL `1 ≤ X ≤ Y`,
with NO smoothness restriction):
`(X * Y)! = lcmLayersProduct (X * Y) X * Q_full(X, Y) * E_tail(X, Y)`. -/
private theorem subst_projectedProduct_unit {m : ℕ} (σ : Fin n → PTm m) (e : PTm 2) (X Y : PTm n) :
    Syn.subst σ (projectedProduct unitWeight e X Y zero) =
      projectedProduct unitWeight e (Syn.subst σ X) (Syn.subst σ Y) zero := by
  simp [projectedProduct, subst_ap2, subst_pairT]

private theorem val_exact_decomp {m : ℕ} {Δ : List (Fm PTm m)} (X Y q : PTm m)
    (hx : Δ ⊢[PRAAx] le one X) (hxy : Δ ⊢[PRAAx] le X Y) (hq : Δ ⊢[PRAAx] prime q) :
    Δ ⊢[PRAAx] val q (fact (X * Y)) ≐
      val q (lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero)) := by
  have hvr : Δ ⊢[PRAAx] val q (lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero)) ≐
      val q (lcmLayersProduct (X * Y) X) +
        (val q (projectedProduct unitWeight windowProfile X Y zero) +
          val q (projectedProduct unitWeight excessOnlyProfile X Y zero)) :=
    (ValuationMul.val_mul hq (lcmLayersProduct_pos (Γ := Δ) _ _)
        (pos_mul' (projectedProduct_unitWeight_pos (Γ := Δ) _ _ _)
          (projectedProduct_unitWeight_pos (Γ := Δ) _ _ _))).eqTrans
      (congrAdd (.eqRefl _) (ValuationMul.val_mul hq
        (projectedProduct_unitWeight_pos (Γ := Δ) _ _ _)
        (projectedProduct_unitWeight_pos (Γ := Δ) _ _ _)))
  refine Prf.eqTrans ?_ hvr.eqSymm
  ipra_cases (lt_or_le Y q) as [large, small] with [hq, hx, hxy]
  · have hvl := val_lcmLayersProduct_gt_eq_fact X Y q hq hx large
    have hvq := val_projectedProduct_unitWeight_gt windowProfile X Y q hq large
    have hve := val_projectedProduct_unitWeight_gt excessOnlyProfile X Y q hq large
    exact hvl.eqSymm.eqTrans (((add_zero _).eqSymm).eqTrans
      (congrAdd (.eqRefl _) (((add_zero _).eqSymm).eqTrans (congrAdd hvq.eqSymm hve.eqSymm))))
  · have hf := factorial_higher X Y q hx hxy hq
    have hvl := val_lcmLayersProduct (X * Y) X q hq
    have hvq := (val_projectedProduct_unitWeight_le windowProfile X Y q hq small).eqTrans
      (window_profile_at X Y q)
    have hve := (val_projectedProduct_unitWeight_le excessOnlyProfile X Y q hq small).eqTrans
      (excess_only_profile_at X Y q)
    exact hf.eqTrans (congrAdd hvl.eqSymm (congrAdd hvq.eqSymm hve.eqSymm))

/-- **Global exact factorial-LCM-window decomposition** (holds for ALL `1 ≤ X ≤ Y`,
with NO smoothness restriction):
`(X * Y)! = lcmLayersProduct (X * Y) X * Q_full(X, Y) * E_tail(X, Y)`. -/
theorem exact_factorial_lcm_window_decomposition (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] fact (X * Y) ≐
      lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero) := by
  have hF_pos := fact_pos (Γ := Γ) (X * Y)
  have hL_pos := lcmLayersProduct_pos (Γ := Γ) (X * Y) X
  have hQ_pos := projectedProduct_unitWeight_pos (Γ := Γ) windowProfile X Y
  have hE_pos := projectedProduct_unitWeight_pos (Γ := Γ) excessOnlyProfile X Y
  have hQE_pos := pos_mul' hQ_pos hE_pos
  have hR_pos := pos_mul' hL_pos hQE_pos
  have h1 : Γ ⊢[PRAAx] dvd (fact (X * Y))
      (lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero)) := by
    refine dvd_of_all_val_le hF_pos hR_pos (.allI (.impI ?_))
    let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
    let Xs := Syn.shift X
    let Ys := Syn.shift Y
    have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
    have hxs : Δ ⊢[PRAAx] le one Xs := by
      simpa only [Xs, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using (Order.shift_le hx).wk
    have hxys : Δ ⊢[PRAAx] le Xs Ys := (Order.shift_le hxy).wk
    have hl_eq : Syn.shift (fact (X * Y)) = fact (Xs * Ys) := by
      simp [Xs, Ys, Syn.shift, fact, subst_ap2]
    have hr_eq : Syn.shift (lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero)) =
      lcmLayersProduct (Xs * Ys) Xs *
        (projectedProduct unitWeight windowProfile Xs Ys zero *
          projectedProduct unitWeight excessOnlyProfile Xs Ys zero) := by
      simp [Xs, Ys, Syn.shift, subst_lcmLayersProduct]
    rw [hl_eq, hr_eq]
    exact le_congr (val_exact_decomp Xs Ys (var 0) hxs hxys hq).eqSymm (.eqRefl _) (le_refl _)
  have h2 : Γ ⊢[PRAAx] dvd
      (lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero))
      (fact (X * Y)) := by
    refine dvd_of_all_val_le hR_pos hF_pos (.allI (.impI ?_))
    let Δ : List (Fm PTm (n + 1)) := (isP (var 0) ≐ one) :: Γ.map Fm.shift
    let Xs := Syn.shift X
    let Ys := Syn.shift Y
    have hq : Δ ⊢[PRAAx] prime (var 0) := prime_of_isP Prf.hyp0
    have hxs : Δ ⊢[PRAAx] le one Xs := by
      simpa only [Xs, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using (Order.shift_le hx).wk
    have hxys : Δ ⊢[PRAAx] le Xs Ys := (Order.shift_le hxy).wk
    have hl_eq : Syn.shift (fact (X * Y)) = fact (Xs * Ys) := by
      simp [Xs, Ys, Syn.shift, fact, subst_ap2]
    have hr_eq : Syn.shift (lcmLayersProduct (X * Y) X *
        (projectedProduct unitWeight windowProfile X Y zero *
          projectedProduct unitWeight excessOnlyProfile X Y zero)) =
      lcmLayersProduct (Xs * Ys) Xs *
        (projectedProduct unitWeight windowProfile Xs Ys zero *
          projectedProduct unitWeight excessOnlyProfile Xs Ys zero) := by
      simp [Xs, Ys, Syn.shift, subst_lcmLayersProduct]
    rw [hl_eq, hr_eq]
    exact le_congr (.eqRefl _) (val_exact_decomp Xs Ys (var 0) hxs hxys hq).eqSymm (le_refl _)
  exact le_antisymm (dvd_le_of_pos h1 hR_pos) (dvd_le_of_pos h2 hF_pos)

/-- Expanded 4-factor exact identity:
`(X * Y)! = lcmLayersProduct (X * Y) X * (primorialLayers X Y * Q_higher(X, Y) * E_tail(X, Y))`. -/
theorem exact_factorial_prime_split (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] fact (X * Y) ≐
      lcmLayersProduct (X * Y) X *
        ((primorialLayers X Y * projectedProduct unitWeight higherOnlyProfile X Y zero) *
          projectedProduct unitWeight excessOnlyProfile X Y zero) := by
  have hdec := exact_factorial_lcm_window_decomposition X Y hx hxy
  have hwin := (weighted_window_split unitWeight X Y zero).eqTrans
    (congrMul (unweighted_prime_window_eq_primorial_layers X Y hx hxy) (.eqRefl _))
  exact hdec.eqTrans (congrMul (.eqRefl _) (congrMul hwin (.eqRefl _)))

-- ============================================================================
-- Section 4: Binary logarithm sandwich & `RiemannIPRA.RH` endpoint
-- ============================================================================

/-- Two-sided `blog` sandwich for the 4-factor exact decomposition
`F = L · ((P · H) · E)` with all four factors positive:
`blog L + blog P + blog H + blog E ≤ blog F ≤ blog L + blog P + blog H + blog E + 3`. -/
theorem blog_fact_dyadic_sandwich (X Y : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    let L := lcmLayersProduct (X * Y) X
    let P := primorialLayers X Y
    let H := projectedProduct unitWeight higherOnlyProfile X Y zero
    let E := projectedProduct unitWeight excessOnlyProfile X Y zero
    Γ ⊢[PRAAx]
      le (blog L + blog P + blog H + blog E) (blog (fact (X * Y))) ⋏
      le (blog (fact (X * Y))) (blog L + blog P + blog H + blog E + num 3) := by
  intro L P H E
  have hF := exact_factorial_prime_split X Y hx hxy
  have hL1 := one_le_of_pos' (Γ := Γ) (lcmLayersProduct_pos (Γ := Γ) (X * Y) X)
  have hH1 := projected_positive (Γ := Γ) unitWeight higherOnlyProfile X Y zero
  have hE1 := projected_positive (Γ := Γ) unitWeight excessOnlyProfile X Y zero
  have hP_eq := unweighted_prime_window_eq_primorial_layers X Y hx hxy
  have hP1 : Γ ⊢[PRAAx] le one P :=
    le_congr (.eqRefl one) hP_eq (projected_positive (Γ := Γ) unitWeight primeOnlyProfile X Y zero)
  have hPH1 : Γ ⊢[PRAAx] le one (P * H) :=
    le_congr (one_mul one) (.eqRefl _) (le_mul_mono hP1 hH1)
  have hPHE1 : Γ ⊢[PRAAx] le one ((P * H) * E) :=
    le_congr (one_mul one) (.eqRefl _) (le_mul_mono hPH1 hE1)
  have hlo1 := blog_add_le_blog_mul hP1 hH1
  have hlo2 := blog_add_le_blog_mul hPH1 hE1
  have hlo3 := blog_add_le_blog_mul hL1 hPHE1
  have hhi1 := blog_mul_le_blog_add_one (Γ := Γ) P H
  have hhi2 := blog_mul_le_blog_add_one (Γ := Γ) (P * H) E
  have hhi3 := blog_mul_le_blog_add_one (Γ := Γ) L ((P * H) * E)
  have hlo : Γ ⊢[PRAAx] le (blog L + blog P + blog H + blog E) (blog (L * ((P * H) * E))) := by
    have s1 : Γ ⊢[PRAAx] le (blog L + (blog P + blog H + blog E)) (blog L + blog ((P * H) * E)) :=
      add_le_add_left (blog L) (le_trans (add_le_add_right (blog E) hlo1) hlo2)
    exact le_congr (by ipra_ring) (.eqRefl _) (le_trans s1 hlo3)
  have hhi : Γ ⊢[PRAAx] le (blog (L * ((P * H) * E))) (blog L + blog P + blog H + blog E + num 3) := by
    have s1 : Γ ⊢[PRAAx] le (blog ((P * H) * E)) (blog P + blog H + one + blog E + one) :=
      le_trans hhi2 (add_le_add_right one (add_le_add_right (blog E) hhi1))
    have s2 : Γ ⊢[PRAAx] le (blog L + blog ((P * H) * E) + one)
        (blog L + (blog P + blog H + one + blog E + one) + one) :=
      add_le_add_right one (add_le_add_left (blog L) s1)
    exact le_trans hhi3 (le_congr (.eqRefl _) (by ipra_ring) s2)
  exact .andI (le_congr (.eqRefl _) (congrAp1 logCode hF.eqSymm) hlo)
    (le_congr (congrAp1 logCode hF.eqSymm) (.eqRefl _) hhi)

/-- **Exact-factorial-layer `RiemannIPRA.RH` endpoint**:
reduces `([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH` on `largeRootRange` to
dyadic bounds comparing `blog((X · 2X)!)` with `blog(lcmLayersProduct (X · 2X) X) +
blog(Q_higher(X, 2X)) + blog(E_tail(X, 2X))` against `X · blog(pri X)` and
`X · blog(pri (2X))` at `X = rhCutoff`. -/
theorem rh_of_dyadic_factorial_lcm_layers_bounds
    (P1 P2 P3 : PTm 1)
    (h1 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (rhCutoff * blog (pri (num 2 * rhCutoff)) +
          (blog (lcmLayersProduct (rhCutoff * (num 2 * rhCutoff)) rhCutoff) +
           blog (projectedProduct unitWeight higherOnlyProfile rhCutoff (num 2 * rhCutoff) zero) +
           blog (projectedProduct unitWeight excessOnlyProfile rhCutoff (num 2 * rhCutoff) zero)))
        (blog (fact (rhCutoff * (num 2 * rhCutoff))) + rhCutoff * P1))
    (h2 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (blog (fact (rhCutoff * (num 2 * rhCutoff))))
        (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)) +
         (blog (lcmLayersProduct (rhCutoff * (num 2 * rhCutoff)) rhCutoff) +
          blog (projectedProduct unitWeight higherOnlyProfile rhCutoff (num 2 * rhCutoff) zero) +
          blog (projectedProduct unitWeight excessOnlyProfile rhCutoff (num 2 * rhCutoff) zero)) +
         rhCutoff * P2))
    (h3 : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (rhCutoff * (blog (pri rhCutoff) + blog (pri rhCutoff)) +
          (blog (lcmLayersProduct (rhCutoff * (num 2 * rhCutoff)) rhCutoff) +
           blog (projectedProduct unitWeight higherOnlyProfile rhCutoff (num 2 * rhCutoff) zero) +
           blog (projectedProduct unitWeight excessOnlyProfile rhCutoff (num 2 * rhCutoff) zero)))
        (blog (fact (rhCutoff * (num 2 * rhCutoff))) + rhCutoff * P3))
    (hbud_fwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le (P1 + one + P2)
        (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff))))))
    (hbud_bwd : ([largeRootRange] : List (Fm PTm 1)) ⊢[PRAAx]
      le ((P3 + one) + one)
        (rhRoot * (num 63992 * ((num 1 + blog (num 2 * rhCutoff)) *
          (num 1 + blog (num 2 * rhCutoff)))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let Δ : List (Fm PTm 1) := [largeRootRange]
  let X : PTm 1 := rhCutoff
  let Y : PTm 1 := num 2 * rhCutoff
  let L : PTm 1 := lcmLayersProduct (X * Y) X
  let P : PTm 1 := primorialLayers X Y
  let H : PTm 1 := projectedProduct unitWeight higherOnlyProfile X Y zero
  let E : PTm 1 := projectedProduct unitWeight excessOnlyProfile X Y zero
  let Qp : PTm 1 := projectedProduct unitWeight primeOnlyProfile X Y zero
  have hx : Δ ⊢[PRAAx] le one rhCutoff := by ipra_le 𝔞 (var 0) + 99
  have h3_le_X : Δ ⊢[PRAAx] le (num 3) (rhCutoff * one) := by ipra_le 𝔞 (var 0) + 97
  have hxy : Δ ⊢[PRAAx] le rhCutoff (num 2 * rhCutoff) := by ipra_le 𝔞 rhCutoff
  have hsand := blog_fact_dyadic_sandwich (Γ := Δ) X Y hx hxy
  have hblogP : Δ ⊢[PRAAx] blog Qp ≐ blog P :=
    congrAp1 logCode (unweighted_prime_window_eq_primorial_layers X Y hx hxy)
  have hsum_eq : Δ ⊢[PRAAx] blog L + blog P + blog H + blog E ≐
      blog Qp + (blog L + blog H + blog E) :=
    (congrAdd (congrAdd (congrAdd (.eqRefl _) hblogP.eqSymm) (.eqRefl _)) (.eqRefl _)).eqTrans
      (by ipra_ring)
  have hF_up : Δ ⊢[PRAAx] le (blog (fact (X * Y)))
      (blog Qp + X * one + (blog L + blog H + blog E)) := by
    have s1 := le_trans hsand.andE₂ (add_le_add_left (blog L + blog P + blog H + blog E) h3_le_X)
    have s2 := le_congr (.eqRefl _) (congrAdd hsum_eq (.eqRefl (X * one))) s1
    exact le_congr (.eqRefl _) (by ipra_ring) s2
  have hF_lo : Δ ⊢[PRAAx] le (blog Qp + (blog L + blog H + blog E)) (blog (fact (X * Y))) :=
    le_congr hsum_eq (.eqRefl _) hsand.andE₁
  have h1' : Δ ⊢[PRAAx] le (X * blog (pri Y)) (blog Qp + X * (P1 + one)) :=
    le_of_add_le_add_right (c := blog L + blog H + blog E)
      (le_congr (.eqRefl _) (by ipra_ring) (le_trans h1 (add_le_add_right (X * P1) hF_up)))
  have h2' : Δ ⊢[PRAAx] le (blog Qp) (X * (blog (pri X) + blog (pri X)) + X * P2) :=
    le_of_add_le_add_right (c := blog L + blog H + blog E)
      (le_congr (.eqRefl _) (by dsimp only [X, Y, L, H, E]; ipra_ring) (le_trans hF_lo h2))
  have h3' : Δ ⊢[PRAAx] le (X * (blog (pri X) + blog (pri X))) (blog Qp + X * (P3 + one)) :=
    le_of_add_le_add_right (c := blog L + blog H + blog E)
      (le_congr (.eqRefl _) (by ipra_ring) (le_trans h3 (add_le_add_right (X * P3) hF_up)))
  exact rh_of_unweighted_dyadic_window_sandwich (P1 + one) P2 (P3 + one) h1' h2' h3' hbud_fwd hbud_bwd

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ExactFactorialWindowAndPrimorialLayersRH
