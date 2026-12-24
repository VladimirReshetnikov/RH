import IPRADerivations.AnalyticNumberTheory.Riemann.ExcessReading
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeProductReading
import IPRADerivations.AnalyticNumberTheory.Riemann.BinaryLogarithmBounds
import IPRADerivations.Algebra.PolynomialWords.RootDegreeReading
import IPRADerivations.Algebra.PolynomialWords.RootCount
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.ChebyshevBounds
import IPRADerivations.Foundations.NaturalDistance
import IPRADerivations.Foundations.NegativeTranslation
import IPRADerivations.Core.Pairing

/-!
# Standalone Ordinary-RH Endpoint and Exact `lcmu` Identification Outside `GRH/`

This module formalizes the exact reduction of the literal single-variable Riemann Hypothesis
sentence `RiemannIPRA.RH` inside embedded iPRA (`Γ ⊢[PRAAx] φ`), with zero `GRH/` imports:

1. **Section 1 — Multiplicative Packet Aggregate Recursion**:
   - `agg_prod_eq_of_rec`: multiplicative analogue of `SumAlgebra.agg_sum_eq_of_rec`,
     identifying a compiled `prodTo` aggregate with any recurrence satisfying the same base
     value `1` and step multiplication.
   - `agg_eq_prod`: identifies a compiled `prodTo` aggregate with a library product `prodF`.

2. **Section 2 — Unconditional Degree-1 Evaluation of `rootDegree`**:
   - `mask_any_zero`: the divisibility mask `[k mod 1 = 0]` is `1` for every `k`.
   - `factorSum_degree_one_eq_rootCount`: for any `p, j, w`, `factorSum(p, j, 1, w) = rootCount(p, 1, w)`
     (independent of `j`).
   - `rootDegree_one_of_primeTest`: for any `p` passing `primeCode(p) ≥ 1` and any `j`,
     `rootDegree(1, 0, 0, 1, p, j) = 1`.
   - `rootDegree_degreeTm_zero`: `rootDegree(degreeTm 0, 0, 0, 1, p, j) = 1`.

3. **Section 3 — Exact Identification `primeProduct(1, 0, 0, 1, X) = lcmu X`**:
   - `val_lcmu_le_blog`: `v_p(lcmu X) ≤ blog X` for every prime `p`.
   - `inner_product_degree_one`: for `p` passing `primeCode(p) ≥ 1`, the inner prime-power product
     equals `p^{v_p(lcmu X)}`.
   - `outer_body_degree_one`: every outer factor matches `FactorVector.fB p (lcmu X)`.
   - `R_above_cutoff_eq`: primes strictly above `X` contribute factor `1` to `R _ (lcmu X)`.
   - `primeProduct_degree_one_eq_lcmu`: `primeProduct(degreeTm 0, 0, 0, 1, X) = lcmu X` for all `X`.

4. **Section 4 — Standalone `RiemannIPRA.RH` Endpoints & Unconditional Small-Cutoff Discharge**:
   - `bitsTm_degree_one_eq_blog_lcmu` and `allowTm_degree_one_eq`.
   - `excess_zero_of_gap`, `rh_of_signed_bounds`, `trN_RH`, `rh_of_classical`,
     `rh_of_classical_signed_bounds`.
   - `rh_of_lcmu_blog_bounds`, `rh_of_classical_lcmu_blog_bounds`,
     `rh_of_lcmu_ratio_bounds`, `rh_of_classical_lcmu_ratio_bounds`.
   - `blog_lcmu_le_four_mul`, `rh_excess_zero_of_eight_cutoff_le_price`,
     `allowPoly1_cutoff_lower`, `rh_excess_zero_of_isqrt_lt`,
     `rh_of_large_lcmu_ratio_bounds`, `rh_of_classical_large_lcmu_ratio_bounds`:
     using `ChebyshevBounds.lcmu_upper`, `RiemannIPRA.RH` holds unconditionally for all
     `isqrt(t + 100) < 511000` (i.e. `n < 2.61121 × 10^{11}`), leaving only the two
     `lcmu` ratio inequalities on `largeRootRange` (`isqrt(t + 100) ≥ 511000`).
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_le)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx proof_translation qf_conservative)
open LeanProofs.IPRA.Signum (sg)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Section 1: Multiplicative Packet Aggregate Recursion -/

/-- A compiled product is determined by its initial value `1` and its step multiplication. -/
theorem agg_prod_eq_of_rec {name : String} (b : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (J : PTm k) (s : PTm (k + 1))
    (h0 : Γ ⊢[PRAAx] Syn.subst (Syn.inst zero) s ≐ succ zero)
    (hs : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      Syn.subst (Syn.repl (succ (var 0))) s ≐ s * bodyAt b (var 0) (fun i => Syn.shift (w i))) :
    Γ ⊢[PRAAx] aggAt .product b J w ≐ Syn.subst (Syn.inst J) s := by
  let I : Fm PTm ((k + 1) + 1) := var 0 ≐ Syn.shift s
  have h := agg_prod_ind (Γ := Γ) b w J I trivial
    (by
      have he : Syn.subst (Syn.inst (succ zero)) (Syn.subst (Syn.up (Syn.inst zero)) (Syn.shift s)) =
          Syn.subst (Syn.inst zero) s := by
        rw [Syn.subst_up_shift, Syn.subst_inst_shift]
      simp only [I, Fm.subst_eq, Syn.subst_var, he]
      exact h0.eqSymm)
    (by
      have he : ∀ (a : PTm (k + 1)),
          Syn.subst (Syn.inst a) (Syn.subst (Syn.up (Syn.repl (succ (var 0)))) (Syn.shift s)) =
            Syn.subst (Syn.repl (succ (var 0))) s := by
        intro a; rw [Syn.subst_up_shift, Syn.subst_inst_shift]
      have he1 : Syn.subst (Syn.inst (aggAt .product b (var 0) (fun i => Syn.shift (w i)))) (Syn.shift s) = s :=
        Syn.subst_inst_shift _ _
      simp only [I, Fm.subst_eq, Syn.subst_var, Syn.inst_zero, he, he1]
      exact (congrMul (Prf.hyp1 : (lt (var 0) (Syn.shift J) :: _ :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .product b (var 0) (fun i => Syn.shift (w i)) ≐ s) (.eqRefl _)).eqTrans
        (hs.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))).eqSymm)
  simpa only [I, Fm.subst_eq, Syn.subst_var, Syn.up_zero, Syn.inst_zero, Syn.subst_up_shift,
    Syn.subst_inst_shift] using h

/-- A compiled product and a library product with the same factors below the bound are equal. -/
theorem agg_eq_prod {name : String} (body : E (name :: ctx)) (g : PTm 2) (w : Fin ctx.length → PTm k)
    (x J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun l => Syn.shift (w l)) ≐ inst2 g (var 0) (Syn.shift x)) :
    Γ ⊢[PRAAx] aggAt .product body J w ≐ ap2 (prodF g) J x := by
  simpa only [subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    agg_prod_eq_of_rec body w J (ap2 (prodF g) (var 0) (Syn.shift x))
      (by
        simpa only [subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
          prod_zero g x)
      (by
        simp only [subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        exact (prod_succ' g _ _).eqTrans (congrMul (.eqRefl _) hf.eqSymm))

/-! ## Section 2: Unconditional Degree-1 Evaluation of `rootDegree` -/

/-- The divisibility mask `[k mod 1 = 0]` is `1` for every `k`. -/
theorem mask_any_zero (W : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] maskVal W zero ≐ succ zero := by
  have hz1 : Γ ⊢[PRAAx] (zero + num 1 : PTm k) ≐ succ zero := zero_add _
  have hlt : Γ ⊢[PRAAx] lt (pmod (W 1) (succ zero)) (succ zero) :=
    pmod_lt (W 1) (succ zero) (le_refl _)
  have h0 : Γ ⊢[PRAAx] pmod (W 1) (zero + num 1) ≐ num 0 :=
    (pmod_congr (.eqRefl _) hz1).eqTrans (le_antisymm (Order.le_of_lt_succ hlt) (zero_le _))
  exact eqBit_of_eq h0

/-- For any `p, j, w`, `factorSum(p, j, 1, w) = rootCount(p, 1, w)`, independent of `j`. -/
theorem factorSum_degree_one_eq_rootCount (p j w : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p j (succ zero) w) ≐
      rootCount p (succ zero) w := by
  let V := four p j (succ zero) w
  have hstep : Γ ⊢[PRAAx] aggAt .total fsBody (succ zero) V ≐ bodyAt fsBody zero V :=
    (agg_sum_succ fsBody zero V).eqTrans ((congrAdd (agg_zero_total fsBody V) (.eqRefl _)).eqTrans (zero_add _))
  have hrow : Γ ⊢[PRAAx] bodyAt fsBody zero V ≐
      aggAt .total fsInner (pw p (zero + num 1)) (Fin.cases zero V) :=
    (readFs zero V).eqTrans
      ((congrMul ((congrMul (mask_any_zero V) (zero_add _)).eqTrans (one_mul _)) (.eqRefl _)).eqTrans
        (one_mul _))
  have hJ : Γ ⊢[PRAAx] pw p (zero + num 1) ≐ p :=
    (congrAp2 powF (zero_add _) (.eqRefl p)).eqTrans (pw_one p)
  have hsum : Γ ⊢[PRAAx] aggAt .total fsInner (pw p (zero + num 1)) (Fin.cases zero V) ≐
      ap2 (sumF linB) p (pairT p (pairT (succ zero) w)) := by
    refine (agg_eq_sum fsInner linB (Fin.cases zero V) (pairT p (pairT (succ zero) w))
      (pw p (zero + num 1)) ?_).eqTrans (congrAp2 (sumF linB) hJ (.eqRefl _))
    simp only [shift_pairT]
    let ws : Fin 5 → PTm (k + 1) :=
      fun l => Syn.shift (Fin.cases (motive := fun _ => PTm k) zero V l)
    exact (readFsInner (var 0) ws).eqTrans
      ((inner_first ws (var 0) shf_zero_add_one).eqTrans
        (lin_term (Syn.shift p) (Syn.shift (succ zero)) (Syn.shift w) (var 0)).eqSymm)
  exact (readAgg (Γ := Γ) .total "t" fsBody (readVar _ _)).eqTrans
    (hstep.eqTrans (hrow.eqTrans hsum))

/-- At degree `1`, `rootDegree(1, 0, 0, 1, p, j) = 1` for every `p` passing `primeCode` and every `j`. -/
theorem rootDegree_one_of_primeTest (p j : PTm k)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six (succ zero) zero zero (succ zero) p j) ≐
      succ zero := by
  have hp2 : Γ ⊢[PRAAx] le (num 2) p := (test_facts hpc).andE₁
  refine (readRootDegree (succ zero) p j).eqTrans ((ite_of_succ (leBit_of_le hp2)).eqTrans ?_)
  refine .orE (zero_or_succ j) ?_ ?_
  · have hj : ((j ≐ zero) :: Γ) ⊢[PRAAx] j ≐ zero := Prf.hyp0
    have hb : ((j ≐ zero) :: Γ) ⊢[PRAAx] zeroBit j ≐ succ zero :=
      (congrMul (leBit_of_le (le_congr hj.eqSymm (.eqRefl _) (le_refl _)))
        (leBit_of_le (zero_le _))).eqTrans (one_mul _)
    exact ite_of_succ hb
  · have hj : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have hj1 : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] le (succ zero) j :=
      le_congr (.eqRefl _) hj.eqSymm (Order.succ_le_succ (zero_le _))
    have hb : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] zeroBit j ≐ zero :=
      (congrMul (leBit_of_lt hj1) (.eqRefl _)).eqTrans (zero_mul _)
    have hres : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] residueTm (succ zero) p ≐ monus p (succ zero) :=
      residue_eq (succ zero) p (le_refl _) hp2.wk
    have hg1 : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx]
        gcd (succ zero) (monus p (succ zero)) ≐ succ (pred (gcd (succ zero) (monus p (succ zero)))) :=
      Foundations.ChineseRemainder.gcd_pos (Common.succ_pos zero)
    have hgcd_one : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx]
        gcd (succ zero) (monus p (succ zero)) ≐ succ zero :=
      DiophantineNumberTheory.Coprime.eq_one_of_dvd_one hg1 (gcd_dvd_at hg1).andE₁
    exact (ite_of_zero hb).eqTrans
      ((four_congr PacketPolynomial.factorSum (.eqRefl _) (.eqRefl _) (.eqRefl _) hres).eqTrans
        ((factorSum_degree_one_eq_rootCount p j (monus p (succ zero))).eqTrans
          ((first_layer_count p (succ zero) (monus p (succ zero)) (le_refl _)).eqSymm.eqTrans
            ((first_layer_gcd hpc.wk hp2.wk (le_refl _)).eqTrans hgcd_one))))

/-- `rootDegree(degreeTm 0, 0, 0, 1, p, j) = 1` for every `p` passing `primeCode` and every `j`. -/
theorem rootDegree_degreeTm_zero (p j : PTm k)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six (degreeTm zero) zero zero (succ zero) p j) ≐
      succ zero := by
  have h1 : Γ ⊢[PRAAx] degreeTm zero ≐ succ zero := zero_add _
  refine (congrApp PacketPolynomial.rootDegree ?_).eqTrans (rootDegree_one_of_primeTest p j hpc)
  intro i
  rcases casesSix i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _

/-! ## Section 3: Exact Identification `primeProduct(1, 0, 0, 1, X) = lcmu X` -/

private theorem val_lcmu_le_blog {p X : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] le (AnalyticNumberTheory.Valuation.val p (AnalyticNumberTheory.LcmUpto.lcmu X))
      (blog X) := by
  let e := AnalyticNumberTheory.Valuation.val p (AnalyticNumberTheory.LcmUpto.lcmu X)
  refine .orE (zero_or_succ e) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · have hpe : ((e ≐ succ (pred e)) :: Γ) ⊢[PRAAx] le (pw p e) X :=
      AnalyticNumberTheory.LcmUpto.pw_val_le_of_pos hp.wk Prf.hyp0
    exact le_blog_of_pw_le (le_trans (pw_le_pw e hp.wk.andE₁) hpe)

private theorem inner_product_degree_one (p X : PTm k)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    let w5 : Fin 5 → PTm k := five (degreeTm zero) zero zero (succ zero) X
    Γ ⊢[PRAAx] aggAt .product innerBody (blog X) (Fin.cases p w5) ≐
      pw p (AnalyticNumberTheory.Valuation.val p (AnalyticNumberTheory.LcmUpto.lcmu X)) := by
  intro w5
  let e := AnalyticNumberTheory.Valuation.val p (AnalyticNumberTheory.LcmUpto.lcmu X)
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_of_test hpc
  have he_le : Γ ⊢[PRAAx] le e (blog X) := val_lcmu_le_blog hp
  let s : PTm (k + 1) := pw (Syn.shift p) (meet (var 0) (Syn.shift e))
  have hrec := agg_prod_eq_of_rec (Γ := Γ) innerBody (Fin.cases p w5) (blog X) s
    (by
      have hsub : Syn.subst (Syn.inst zero) s = pw p (meet zero e) := by
        simp [s, pw, meet, Syn.subst_inst_shift]
      rw [hsub]
      exact (congrAp2 powF (meet_left (zero_le e)) (.eqRefl p)).eqTrans (pw_zero p))
    (by
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift (blog X)) :: Γ.map Fm.shift
      let ps := Syn.shift p
      let Xs := Syn.shift X
      let es := Syn.shift e
      have hsub_s : Syn.subst (Syn.repl (succ (var 0))) s = pw ps (meet (succ (var 0)) es) := by
        simp [s, ps, es, pw, meet, subst_repl_shift]
      have hps_test : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode ps) := (shift_prime hpc).wk
      have hps : Δ ⊢[PRAAx] Primes.prime ps := prime_of_test hps_test
      have he_eq : es = AnalyticNumberTheory.Valuation.val ps (AnalyticNumberTheory.LcmUpto.lcmu Xs) := by
        simp [es, e, ps, Xs, Syn.shift]
      have hread : Δ ⊢[PRAAx]
          bodyAt innerBody (var 0) (fun l => Syn.shift ((Fin.cases p w5 : Fin 6 → PTm k) l)) ≐
            sg (leBit (pw ps (var 0 + num 1)) Xs) *
              pw ps (app PacketPolynomial.rootDegree
                (six (Syn.shift (degreeTm zero)) zero zero (succ zero) ps (var 0 + num 1))) +
            monus (succ zero) (leBit (pw ps (var 0 + num 1)) Xs) * num 1 := by
        simpa [w5, ps, Xs, Syn.shift] using
          readInner (Γ := Δ) (var 0) (fun l => Syn.shift ((Fin.cases p w5 : Fin 6 → PTm k) l))
      have hd_eq : Syn.shift (degreeTm zero : PTm k) = degreeTm zero := by
        simp [degreeTm, Syn.shift]
      have hi1 : Δ ⊢[PRAAx] var 0 + num 1 ≐ succ (var 0) := succ_eq_add_one' (.eqRefl _) |>.eqSymm
      have hpw_eq : Δ ⊢[PRAAx] pw ps (var 0 + num 1) ≐ pw ps (succ (var 0)) :=
        congrAp2 powF hi1 (.eqRefl ps)
      change Δ ⊢[PRAAx] Syn.subst (Syn.repl (succ (var 0))) s ≐ s * _
      rw [hsub_s]
      refine .orE (lt_or_le (var 0) es) ?_ ?_
      · -- `i < e`: `p^{i+1} ≤ p^e ≤ X`, factor is `p^1 = p`.
        let Ξ : List (Fm PTm (k + 1)) := lt (var 0) es :: Δ
        have hlt : Ξ ⊢[PRAAx] lt (var 0) es := Prf.hyp0
        have hepos : Ξ ⊢[PRAAx] es ≐ succ (pred es) :=
          Common.pos_of_one_le (le_trans (Common.one_le_succ (var 0)) hlt)
        have hpe_le : Ξ ⊢[PRAAx] le (pw ps es) Xs := by
          rw [he_eq] at hepos ⊢
          exact AnalyticNumberTheory.LcmUpto.pw_val_le_of_pos hps.wk hepos
        have hpi_le : Ξ ⊢[PRAAx] le (pw ps (var 0 + num 1)) Xs :=
          le_trans (le_congr hpw_eq.wk.eqSymm (.eqRefl _) (pw_le_pw_exp (le_trans le_one_two hps.wk.andE₁) hlt)) hpe_le
        have hdeg : Ξ ⊢[PRAAx]
            app PacketPolynomial.rootDegree
              (six (Syn.shift (degreeTm zero)) zero zero (succ zero) ps (var 0 + num 1)) ≐ succ zero := by
          rw [hd_eq]; exact rootDegree_degreeTm_zero ps (var 0 + num 1) hps_test.wk
        have hbody : Ξ ⊢[PRAAx]
            bodyAt innerBody (var 0) (fun l => Syn.shift ((Fin.cases p w5 : Fin 6 → PTm k) l)) ≐ ps :=
          hread.wk.eqTrans ((ite_of_succ (leBit_of_le hpi_le)).eqTrans
            ((congrAp2 powF hdeg (.eqRefl ps)).eqTrans (pw_one ps)))
        have hL : Ξ ⊢[PRAAx] pw ps (meet (succ (var 0)) es) ≐ pw ps (succ (var 0)) :=
          congrAp2 powF (meet_left hlt) (.eqRefl ps)
        have hR : Ξ ⊢[PRAAx] s ≐ pw ps (var 0) :=
          congrAp2 powF (meet_left (le_of_lt hlt)) (.eqRefl ps)
        exact hL.eqTrans ((pw_succ ps (var 0)).eqTrans (congrMul hR.eqSymm hbody.eqSymm))
      · -- `e ≤ i`: `X < p^{e+1} ≤ p^{i+1}`, factor is `1`.
        let Ξ : List (Fm PTm (k + 1)) := le es (var 0) :: Δ
        have hle : Ξ ⊢[PRAAx] le es (var 0) := Prf.hyp0
        have hXlt : Ξ ⊢[PRAAx] lt Xs (pw ps (succ es)) := by
          rw [he_eq]; exact (AnalyticNumberTheory.LcmUpto.lcm_valuation hps.wk Xs).andE₂
        have hXlt_i : Ξ ⊢[PRAAx] lt Xs (pw ps (var 0 + num 1)) :=
          lt_of_lt_of_le hXlt
            (le_congr (.eqRefl _) hpw_eq.wk.eqSymm
              (pw_le_pw_exp (le_trans le_one_two hps.wk.andE₁) (Order.succ_le_succ hle)))
        have hbody : Ξ ⊢[PRAAx]
            bodyAt innerBody (var 0) (fun l => Syn.shift ((Fin.cases p w5 : Fin 6 → PTm k) l)) ≐ succ zero :=
          hread.wk.eqTrans (ite_of_zero (leBit_of_lt hXlt_i))
        have hL : Ξ ⊢[PRAAx] pw ps (meet (succ (var 0)) es) ≐ pw ps es :=
          congrAp2 powF (meet_right (le_trans hle (le_succ_self (var 0)))) (.eqRefl ps)
        have hR : Ξ ⊢[PRAAx] s ≐ pw ps es :=
          congrAp2 powF (meet_right hle) (.eqRefl ps)
        exact hL.eqTrans ((Common.mul_one_right _).eqSymm.eqTrans (congrMul hR.eqSymm hbody.eqSymm)))
  have hsubJ : Syn.subst (Syn.inst (blog X)) s = pw p (meet (blog X) e) := by
    simp [s, pw, meet, Syn.subst_inst_shift]
  rw [hsubJ] at hrec
  exact hrec.eqTrans (congrAp2 powF (meet_right he_le) (.eqRefl p))

private theorem outer_body_degree_one (p X : PTm k) :
    let w5 : Fin 5 → PTm k := five (degreeTm zero) zero zero (succ zero) X
    Γ ⊢[PRAAx] bodyAt outerBody p w5 ≐
      inst2 AnalyticNumberTheory.FactorVector.fB p (AnalyticNumberTheory.LcmUpto.lcmu X) := by
  intro w5
  rw [AnalyticNumberTheory.FactorVector.inst2_fB]
  refine (readOuter p w5).eqTrans ?_
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · have h0 : ((ap1 primeCode p ≐ zero) :: Γ) ⊢[PRAAx] ap1 primeCode p ≐ zero := Prf.hyp0
    have hlhs : ((ap1 primeCode p ≐ zero) :: Γ) ⊢[PRAAx]
        sg (ap1 primeCode p) * aggAt .product innerBody (blog X) (Fin.cases p w5) +
          monus (succ zero) (ap1 primeCode p) * num 1 ≐ succ zero :=
      ite_of_zero h0
    refine .orE (AnalyticNumberTheory.Valuation.isP_01 p) ?_ ?_
    · exact hlhs.wk.eqTrans (AnalyticNumberTheory.FactorVector.f_zero Prf.hyp0).eqSymm
    · have hp1 : ((AnalyticNumberTheory.Valuation.isP p ≐ succ zero) :: (ap1 primeCode p ≐ zero) :: Γ) ⊢[PRAAx]
          AnalyticNumberTheory.Valuation.isP p ≐ one := Prf.hyp0
      have htest := test_of_prime (AnalyticNumberTheory.Valuation.prime_of_isP hp1)
      exact .botE _ (succ_ne_zero' _ (htest.eqSymm.eqTrans h0.wk))
  · have hpos : ((ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ) ⊢[PRAAx]
        le (succ zero) (ap1 primeCode p) :=
      Common.one_le_of_pos Prf.hyp0
    have hprime : ((ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ) ⊢[PRAAx]
        Primes.prime p := prime_of_test hpos
    have hisP : ((ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ) ⊢[PRAAx]
        AnalyticNumberTheory.Valuation.isP p ≐ succ zero :=
      AnalyticNumberTheory.Valuation.isP_of_prime hprime
    exact (ite_of_succ Prf.hyp0).eqTrans
      ((inner_product_degree_one p X hpos).eqTrans
        (AnalyticNumberTheory.FactorVector.f_one hisP).eqSymm)

private theorem R_above_cutoff_eq (X d : PTm k) :
    Γ ⊢[PRAAx]
      AnalyticNumberTheory.FactorVector.R (succ X + d) (AnalyticNumberTheory.LcmUpto.lcmu X) ≐
        AnalyticNumberTheory.FactorVector.R (succ X) (AnalyticNumberTheory.LcmUpto.lcmu X) := by
  let P : Fm PTm (k + 1) :=
    AnalyticNumberTheory.FactorVector.R (Syn.shift (succ X) + var 0)
      (Syn.shift (AnalyticNumberTheory.LcmUpto.lcmu X)) ≐
      Syn.shift (AnalyticNumberTheory.FactorVector.R (succ X) (AnalyticNumberTheory.LcmUpto.lcmu X))
  have h := qfIndUpTo (Γ := Γ) (P := P) d trivial
    (by
      simp only [P, Fm.subst_eq, AnalyticNumberTheory.FactorVector.subst_R, PTm.subst_add,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact congrAp2 (prodF AnalyticNumberTheory.FactorVector.fB) (add_zero _) (.eqRefl _))
    (by
      simp only [P, Fm.subst_eq, AnalyticNumberTheory.FactorVector.subst_R, PTm.subst_add,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift d) :: P :: Γ.map Fm.shift
      let Xs := Syn.shift X
      let M := succ Xs + var 0
      have hshift_eq : Syn.shift (AnalyticNumberTheory.LcmUpto.lcmu X) =
          AnalyticNumberTheory.LcmUpto.lcmu Xs := by
        simp [Xs, Syn.shift]
      have hsucc_eq : Δ ⊢[PRAAx] Syn.shift (succ X) + succ (var 0) ≐ succ M := by
        simpa [M, Xs, Syn.shift, ConciseIPRA.PTm.subst_succ] using
          add_succ (Γ := Δ) (succ Xs) (var 0)
      have hXltM : Δ ⊢[PRAAx] lt Xs M := by
        change Δ ⊢[PRAAx] le (succ Xs) (succ Xs + var 0)
        exact le_add_right (succ Xs) (var 0)
      have hfac : Δ ⊢[PRAAx] pw M (AnalyticNumberTheory.Valuation.isP M *
          AnalyticNumberTheory.Valuation.val M (AnalyticNumberTheory.LcmUpto.lcmu Xs)) ≐ succ zero := by
        refine .orE (AnalyticNumberTheory.Valuation.isP_01 M) ?_ ?_
        · exact AnalyticNumberTheory.FactorVector.f_zero Prf.hyp0
        · have hv0 : ((AnalyticNumberTheory.Valuation.isP M ≐ succ zero) :: Δ) ⊢[PRAAx]
              AnalyticNumberTheory.Valuation.val M (AnalyticNumberTheory.LcmUpto.lcmu Xs) ≐ zero :=
            AnalyticNumberTheory.LcmUpto.val_zero_of_lt_prime
              (AnalyticNumberTheory.Valuation.prime_of_isP Prf.hyp0) hXltM.wk
          exact (AnalyticNumberTheory.FactorVector.f_one Prf.hyp0).eqTrans
            ((congrAp2 powF hv0 (.eqRefl M)).eqTrans (pw_zero M))
      have hstep : Δ ⊢[PRAAx]
          AnalyticNumberTheory.FactorVector.R (Syn.shift (succ X) + succ (var 0))
            (Syn.shift (AnalyticNumberTheory.LcmUpto.lcmu X)) ≐
          AnalyticNumberTheory.FactorVector.R M
            (Syn.shift (AnalyticNumberTheory.LcmUpto.lcmu X)) := by
        refine (congrAp2 (prodF AnalyticNumberTheory.FactorVector.fB) hsucc_eq (.eqRefl _)).eqTrans ?_
        refine (AnalyticNumberTheory.FactorVector.R_succ M _).eqTrans ?_
        rw [hshift_eq]
        exact (congrMul (.eqRefl _) hfac).eqTrans (Common.mul_one_right _)
      have hih : Δ ⊢[PRAAx] P := Prf.hyp1
      exact hstep.eqTrans hih)
  simpa only [P, Fm.subst_eq, AnalyticNumberTheory.FactorVector.subst_R, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h

/-- Exact degree-1 evaluation: `primeProduct(degreeTm 0, 0, 0, 1, X) = lcmu X` for every `X`. -/
theorem primeProduct_degree_one_eq_lcmu (X : PTm k) :
    Γ ⊢[PRAAx] app primeProduct (five (degreeTm zero) zero zero (succ zero) X) ≐
      AnalyticNumberTheory.LcmUpto.lcmu X := by
  let w5 : Fin 5 → PTm k := five (degreeTm zero) zero zero (succ zero) X
  let L := AnalyticNumberTheory.LcmUpto.lcmu X
  have h1 : Γ ⊢[PRAAx] app primeProduct w5 ≐ aggAt .product outerBody (succ X) w5 :=
    (readPrimeProduct w5).eqTrans (aggAt_bound_congr .product outerBody w5 (succ_eq_add_one X).eqSymm)
  have h2 : Γ ⊢[PRAAx] aggAt .product outerBody (succ X) w5 ≐
      AnalyticNumberTheory.FactorVector.R (succ X) L := by
    refine agg_eq_prod outerBody AnalyticNumberTheory.FactorVector.fB w5 L (succ X) ?_
    have hshift_eq : (fun l => Syn.shift (w5 l)) =
        five (degreeTm zero) zero zero (succ zero) (Syn.shift X) := by
      funext l; rcases casesFive l with rfl | rfl | rfl | rfl | rfl <;>
        simp [w5, degreeTm, Syn.shift]
    have hL_eq : Syn.shift L = AnalyticNumberTheory.LcmUpto.lcmu (Syn.shift X) := by
      simp [L, Syn.shift]
    have hb_eq : bodyAt outerBody (var 0) (fun l => Syn.shift (w5 l)) =
        bodyAt outerBody (var 0) (five (degreeTm zero) zero zero (succ zero) (Syn.shift X)) :=
      congrArg (bodyAt outerBody (var 0)) hshift_eq
    rw [hb_eq, hL_eq]
    exact outer_body_degree_one (var 0) (Syn.shift X)
  have h3 : Γ ⊢[PRAAx] AnalyticNumberTheory.FactorVector.R (succ X) L ≐
      AnalyticNumberTheory.FactorVector.R (succ (X + L)) L :=
    (R_above_cutoff_eq X L).eqSymm.eqTrans (congrAp2 (prodF AnalyticNumberTheory.FactorVector.fB) (succ_add X L) (.eqRefl L))
  have hlt : Γ ⊢[PRAAx] lt L (succ (X + L)) := Order.lt_succ_of_le (le_add_left L X)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans
    (AnalyticNumberTheory.FactorVector.reconstruct (AnalyticNumberTheory.LcmUpto.lcmu_pos X) hlt)))

/-! ## Section 4: Standalone `RiemannIPRA.RH` Endpoints & Unconditional Small-Cutoff Discharge -/

/-- `b(A_M(X))` equals `blog(primeProduct(M, 0, 0, 1, X))`. -/
theorem readLogProduct_at (M X : PTm k) :
    Γ ⊢[PRAAx] bitsTm M X ≐ blog (app primeProduct (five M zero zero (succ zero) X)) :=
  readCall1 logCode (readCall5 primeProduct (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
    (readVar _ _))

/-- `b(A_1(X)) = b(lcmu X)` for every `X`. -/
theorem bitsTm_degree_one_eq_blog_lcmu (X : PTm k) :
    Γ ⊢[PRAAx] bitsTm (degreeTm zero) X ≐ blog (AnalyticNumberTheory.LcmUpto.lcmu X) :=
  (readLogProduct_at (degreeTm zero) X).eqTrans
    (congrAp1 logCode (primeProduct_degree_one_eq_lcmu X))

/-- Degree-1 allowance polynomial `64000 · (1 + b(2n))^2` (factored to avoid large unary `num`). -/
abbrev allowPoly1 (n : PTm k) : PTm k :=
  num 64 * num 1000 * ((num 1 + blog (num 2 * n)) * (num 1 + blog (num 2 * n)))

/-- `allowTm (degreeTm 0) n = 64000 · (1 + b(2n))^2`. -/
theorem allowTm_degree_one_eq (n : PTm k) :
    Γ ⊢[PRAAx] allowTm (degreeTm zero) n ≐ allowPoly1 n := by
  have r : Γ ⊢[PRAAx] allowTm (degreeTm zero) n ≐
      num 1000 * pw (degreeTm zero + num 1) (num 4) * pw (zero + num 2) (num 2) *
        pw (num 1 + blog (num 2 * n)) (num 2) :=
    readMul (readMul (readMul (readNum _ _) (readPow (readAdd (readVar _ _) (readNum _ _)) (readNum _ _)))
        (readPow (readAdd (readVar _ _) (readNum _ _)) (readNum _ _)))
      (readPow (readAdd (readNum _ _) (readCall1 logCode (readMul (readNum _ _) (readVar _ _))))
        (readNum _ _))
  have e4 := pw_four_eq (Γ := Γ) (degreeTm zero + num 1)
  have e2 := pw_two_eq (Γ := Γ) (zero + num 2)
  have eR := pw_two_eq (Γ := Γ) (num 1 + blog (num 2 * n))
  unfold allowPoly1
  ipra_lc natEq r +
    1000 * 𝔞 (pw (zero + num 2) (num 2)) * 𝔞 (pw (num 1 + blog (num 2 * n)) (num 2)) * natEq e4 +
    1000 * 𝔞 (degreeTm zero + num 1) ^ 4 * 𝔞 (pw (num 1 + blog (num 2 * n)) (num 2)) * natEq e2 +
    64000 * natEq eR

/-- Object-level endpoint arithmetic: `|a - 2b| ≤ r * A` and `r^2 ≤ N` imply `|a - 2b|^2 ∸ N A^2 = 0`. -/
theorem excess_zero_of_gap {a b r A N : PTm k}
    (hD : Γ ⊢[PRAAx] le (gapTm a b) (r * A)) (hr : Γ ⊢[PRAAx] le (r * r) N) :
    Γ ⊢[PRAAx] monus (gapTm a b * gapTm a b) (N * (A * A)) ≐ zero :=
  le_trans (sq_le_sq hD) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (A * A) hr))

/-! ### Single-binder `RH` formulas (`k = 1`, `t = var 0`, `n = t + 100`) -/

abbrev rhCutoff : PTm 1 := cutoffTm (var 0)
abbrev rhLowBits : PTm 1 := loTm zero (var 0)
abbrev rhHighBits : PTm 1 := hiTm zero (var 0)
abbrev rhRoot : PTm 1 := isqrt rhCutoff
abbrev rhBudget : PTm 1 := budgetTm zero (var 0)
abbrev rhPrice : PTm 1 := rhRoot * rhBudget

/-- Upper signed bound `b(A_1(2n)) ≤ 2 b(A_1(n)) + ⌊√n⌋ · A(1, 0, n)`. -/
abbrev rhForwardBound : Fm PTm 1 := le rhHighBits ((rhLowBits + rhLowBits) + rhPrice)
/-- Lower signed bound `2 b(A_1(n)) ≤ b(A_1(2n)) + ⌊√n⌋ · A(1, 0, n)`. -/
abbrev rhBackwardBound : Fm PTm 1 := le (rhLowBits + rhLowBits) (rhHighBits + rhPrice)

/-- `RiemannIPRA.RH` from the two single-variable signed dyadic bounds. -/
theorem rh_of_signed_bounds (forward : ([] : List (Fm PTm 1)) ⊢[PRAAx] rhForwardBound)
    (backward : ([] : List (Fm PTm 1)) ⊢[PRAAx] rhBackwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  refine .allI ?_
  exact (readExcess zero (var 0)).eqTrans
    (excess_zero_of_gap (absd_le forward backward) (isqrt_le _))

/-- `RiemannIPRA.RH` is its own negative translation (its matrix is an equation). -/
theorem trN_RH : Foundations.NegativeTranslation.trN RiemannIPRA.RH = RiemannIPRA.RH := rfl

/-- A classical-PRA derivation of `RiemannIPRA.RH` yields an intuitionistic one. -/
theorem rh_of_classical (h : ([] : List (Fm PTm 0)) ⊢[CPRAAx] RiemannIPRA.RH) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have t := proof_translation h
  rwa [trN_RH] at t

/-- Classical-PRA derivations of the two single-variable signed bounds yield `RiemannIPRA.RH`. -/
theorem rh_of_classical_signed_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] rhForwardBound)
    (backward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] rhBackwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_signed_bounds (qf_conservative (le_QF _ _) forward) (qf_conservative (le_QF _ _) backward)

/-! ### Pure `lcmu` (Chebyshev `lcm(1, …, n)`) endpoints for `RiemannIPRA.RH` -/

/-- `⌊√n⌋ · 64000 · (1 + b(2n))^2` at cutoff `n = t + 100`. -/
abbrev lcmuPrice (t : PTm k) : PTm k := isqrt (cutoffTm t) * allowPoly1 (cutoffTm t)

/-- `b(lcmu(2n)) ≤ 2 b(lcmu(n)) + ⌊√n⌋ · 64000 · (1 + b(2n))^2`. -/
abbrev lcmuForwardBits : Fm PTm 1 :=
  le (blog (AnalyticNumberTheory.LcmUpto.lcmu (num 2 * rhCutoff)))
    ((blog (AnalyticNumberTheory.LcmUpto.lcmu rhCutoff) +
        blog (AnalyticNumberTheory.LcmUpto.lcmu rhCutoff)) + lcmuPrice (var 0))

/-- `2 b(lcmu(n)) ≤ b(lcmu(2n)) + ⌊√n⌋ · 64000 · (1 + b(2n))^2`. -/
abbrev lcmuBackwardBits : Fm PTm 1 :=
  le (blog (AnalyticNumberTheory.LcmUpto.lcmu rhCutoff) +
        blog (AnalyticNumberTheory.LcmUpto.lcmu rhCutoff))
    (blog (AnalyticNumberTheory.LcmUpto.lcmu (num 2 * rhCutoff)) + lcmuPrice (var 0))

/-- `2 · lcmu(2n) ≤ lcmu(n)^2 · 2^{lcmuPrice t}`. -/
abbrev lcmuRatioForward : Fm PTm 1 :=
  le (num 2 * AnalyticNumberTheory.LcmUpto.lcmu (num 2 * rhCutoff))
    ((AnalyticNumberTheory.LcmUpto.lcmu rhCutoff * AnalyticNumberTheory.LcmUpto.lcmu rhCutoff) *
      pw (num 2) (lcmuPrice (var 0)))

/-- `lcmu(n)^2 ≤ lcmu(2n) · 2^{lcmuPrice t}`. -/
abbrev lcmuRatioBackward : Fm PTm 1 :=
  le (AnalyticNumberTheory.LcmUpto.lcmu rhCutoff * AnalyticNumberTheory.LcmUpto.lcmu rhCutoff)
    (AnalyticNumberTheory.LcmUpto.lcmu (num 2 * rhCutoff) * pw (num 2) (lcmuPrice (var 0)))

private theorem price_eq_lcmuPrice (t : PTm k) :
    Γ ⊢[PRAAx] isqrt (cutoffTm t) * budgetTm zero t ≐ lcmuPrice t :=
  congrMul (.eqRefl _) (allowTm_degree_one_eq (cutoffTm t))

/-- `RiemannIPRA.RH` from the two `blog(lcmu)` inequalities. -/
theorem rh_of_lcmu_blog_bounds (forward : ([] : List (Fm PTm 1)) ⊢[PRAAx] lcmuForwardBits)
    (backward : ([] : List (Fm PTm 1)) ⊢[PRAAx] lcmuBackwardBits) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have hlo := bitsTm_degree_one_eq_blog_lcmu (Γ := []) rhCutoff
  have hhi := bitsTm_degree_one_eq_blog_lcmu (Γ := []) (num 2 * rhCutoff)
  have hP := price_eq_lcmuPrice (Γ := ([] : List (Fm PTm 1))) (var 0)
  exact rh_of_signed_bounds
    (le_congr hhi.eqSymm (congrAdd (congrAdd hlo hlo) hP).eqSymm forward)
    (le_congr (congrAdd hlo hlo).eqSymm (congrAdd hhi hP).eqSymm backward)

/-- Classical-PRA version of `rh_of_lcmu_blog_bounds`. -/
theorem rh_of_classical_lcmu_blog_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] lcmuForwardBits)
    (backward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] lcmuBackwardBits) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_lcmu_blog_bounds (qf_conservative (le_QF _ _) forward) (qf_conservative (le_QF _ _) backward)

/-- `RiemannIPRA.RH` directly from the two pure Chebyshev `lcmu` ratio inequalities. -/
theorem rh_of_lcmu_ratio_bounds (forward : ([] : List (Fm PTm 1)) ⊢[PRAAx] lcmuRatioForward)
    (backward : ([] : List (Fm PTm 1)) ⊢[PRAAx] lcmuRatioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_lcmu_blog_bounds (bits_forward forward) (bits_backward backward)

/-- Classical-PRA version of `rh_of_lcmu_ratio_bounds`. -/
theorem rh_of_classical_lcmu_ratio_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] lcmuRatioForward)
    (backward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] lcmuRatioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_lcmu_ratio_bounds (qf_conservative (le_QF _ _) forward) (qf_conservative (le_QF _ _) backward)

/-! ### Unconditional Small/Medium-Cutoff Discharge via `ChebyshevBounds.lcmu_upper` -/

/-- `blog(lcmu x) ≤ 4 x` for every `x`, directly from `ChebyshevBounds.lcmu_upper`. -/
theorem blog_lcmu_le_four_mul (x : PTm k) :
    Γ ⊢[PRAAx] le (blog (AnalyticNumberTheory.LcmUpto.lcmu x)) (num 4 * x) :=
  le_trans (blog_le_of_le_pw (AnalyticNumberTheory.ChebyshevBounds.lcmu_upper x)) (by ipra_le!)

/-- Whenever `8 * (t + 100) ≤ lcmuPrice t`, the `RH` excess vanishes at `t` unconditionally. -/
theorem rh_excess_zero_of_eight_cutoff_le_price (t : PTm k)
    (h : Γ ⊢[PRAAx] le (num 8 * cutoffTm t) (lcmuPrice t)) :
    Γ ⊢[PRAAx] app excess (five zero zero zero (succ zero) t) ≐ zero := by
  have hlo_eq := bitsTm_degree_one_eq_blog_lcmu (Γ := Γ) (cutoffTm t)
  have hhi_eq := bitsTm_degree_one_eq_blog_lcmu (Γ := Γ) (num 2 * cutoffTm t)
  have hP_eq := price_eq_lcmuPrice (Γ := Γ) t
  have hhi_le : Γ ⊢[PRAAx] le (hiTm zero t) (lcmuPrice t) :=
    le_trans (le_congr hhi_eq.eqSymm (.eqRefl _) (blog_lcmu_le_four_mul (num 2 * cutoffTm t)))
      (by ipra_le sl h)
  have hlo_le : Γ ⊢[PRAAx] le (loTm zero t + loTm zero t) (lcmuPrice t) :=
    le_trans (Common.add_le_add (le_congr hlo_eq.eqSymm (.eqRefl _) (blog_lcmu_le_four_mul (cutoffTm t)))
        (le_congr hlo_eq.eqSymm (.eqRefl _) (blog_lcmu_le_four_mul (cutoffTm t))))
      (by ipra_le sl h)
  have hfwd : Γ ⊢[PRAAx] le (hiTm zero t) ((loTm zero t + loTm zero t) + isqrt (cutoffTm t) * budgetTm zero t) :=
    le_trans hhi_le (le_congr (.eqRefl _) (congrAdd (.eqRefl _) hP_eq.eqSymm) (le_add_left _ _))
  have hbwd : Γ ⊢[PRAAx] le (loTm zero t + loTm zero t) (hiTm zero t + isqrt (cutoffTm t) * budgetTm zero t) :=
    le_trans hlo_le (le_congr (.eqRefl _) (congrAdd (.eqRefl _) hP_eq.eqSymm) (le_add_left _ _))
  exact (readExcess zero t).eqTrans (excess_zero_of_gap (absd_le hfwd hbwd) (isqrt_le _))

/-- Uniform lower bound `64 * 64 * 1000 = 4096000 ≤ allowPoly1 (t + 100)` for every `t`. -/
theorem allowPoly1_cutoff_lower (t : PTm k) :
    Γ ⊢[PRAAx] le (num 64 * num 64 * num 1000) (allowPoly1 (cutoffTm t)) := by
  have h128 : Γ ⊢[PRAAx] le (pw (num 2) (num 7)) (num 2 * cutoffTm t) :=
    le_congr (pw_numeral 2 7).eqSymm (.eqRefl _) (by ipra_le 2 * 𝔞 t + 72)
  have hb7 : Γ ⊢[PRAAx] le (num 7) (blog (num 2 * cutoffTm t)) := le_blog_of_pw_le h128
  have hb8 : Γ ⊢[PRAAx] le (num 8) (num 1 + blog (num 2 * cutoffTm t)) := by ipra_le sl hb7
  unfold allowPoly1
  have hsq : Γ ⊢[PRAAx] le (num 64) ((num 1 + blog (num 2 * cutoffTm t)) * (num 1 + blog (num 2 * cutoffTm t))) := by
    ipra_le (𝔞 (num 1 + blog (num 2 * cutoffTm t)) + 8) * sl hb8
  ipra_le 64000 * sl hsq

/-- For every `t` with `isqrt(t + 100) < 511000` (i.e. `n < 261,121,000,000`), the `RH` excess
vanishes unconditionally in iPRA. -/
theorem rh_excess_zero_of_isqrt_lt (t : PTm k)
    (h : Γ ⊢[PRAAx] lt (isqrt (cutoffTm t)) (num 511 * num 1000)) :
    Γ ⊢[PRAAx] app excess (five zero zero zero (succ zero) t) ≐ zero := by
  apply rh_excess_zero_of_eight_cutoff_le_price
  have hr1 : Γ ⊢[PRAAx] le one (isqrt (cutoffTm t)) := Isqrt.le_of_sq_le (by ipra_le 𝔞 t + 99)
  have hlt : Γ ⊢[PRAAx] lt (cutoffTm t) ((isqrt (cutoffTm t) + one) * (isqrt (cutoffTm t) + one)) := lt_isqrt_succ_sq (cutoffTm t)
  have hA := allowPoly1_cutoff_lower (Γ := Γ) t
  unfold lcmuPrice
  ipra_le 8 * sl hlt + 8 * 𝔞 (isqrt (cutoffTm t)) * sl h + 8 * sl hr1 + 𝔞 (isqrt (cutoffTm t)) * sl hA + 7984 * 𝔞 (isqrt (cutoffTm t)) + 8

/-- The remaining analytic range: `isqrt(t + 100) ≥ 511000` (i.e. `n ≥ 261,121,000,000`). -/
abbrev largeRootRange : Fm PTm 1 := le (num 511 * num 1000) rhRoot

/-- `RiemannIPRA.RH` from the two `lcmu` ratio inequalities on `largeRootRange` only. -/
theorem rh_of_large_lcmu_ratio_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[PRAAx] largeRootRange ⟶ lcmuRatioForward)
    (backward : ([] : List (Fm PTm 1)) ⊢[PRAAx] largeRootRange ⟶ lcmuRatioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  refine .allI ?_
  refine .orE (lt_or_le rhRoot (num 511 * num 1000))
    (rh_excess_zero_of_isqrt_lt (var 0) Prf.hyp0) ?_
  have hfwd := bits_forward (.impE forward.wk Prf.hyp0)
  have hbwd := bits_backward (.impE backward.wk Prf.hyp0)
  have hlo := bitsTm_degree_one_eq_blog_lcmu (Γ := [largeRootRange]) rhCutoff
  have hhi := bitsTm_degree_one_eq_blog_lcmu (Γ := [largeRootRange]) (num 2 * rhCutoff)
  have hP := price_eq_lcmuPrice (Γ := [largeRootRange]) (var 0)
  exact (readExcess zero (var 0)).eqTrans
    (excess_zero_of_gap
      (absd_le
        (le_congr hhi.eqSymm (congrAdd (congrAdd hlo hlo) hP).eqSymm hfwd)
        (le_congr (congrAdd hlo hlo).eqSymm (congrAdd hhi hP).eqSymm hbwd))
      (isqrt_le _))

/-- Classical-PRA version of `rh_of_large_lcmu_ratio_bounds`. -/
theorem rh_of_classical_large_lcmu_ratio_bounds
    (forward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] largeRootRange ⟶ lcmuRatioForward)
    (backward : ([] : List (Fm PTm 1)) ⊢[CPRAAx] largeRootRange ⟶ lcmuRatioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_large_lcmu_ratio_bounds
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)


end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ChebyshevRatioRH
