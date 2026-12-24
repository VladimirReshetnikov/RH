import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.BinomialThree
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DyadicAbelReciprocalWindowBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.UniformConstantGeomShellBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticTwistMertensUpperBounds

/-! # Quadratic-twist window product bounds and two-slope dyadic-Abel cancellation in pure iPRA

Connects Wave 64 (`CoprimeResidueMertensUpperBounds`) and Wave 65
(`QuadraticTwistMertensUpperBounds`) directly to `ReciprocalWindow.layer` and
`ReciprocalWindow.remaining` with zero `GRH/` or `Riemann/` imports:

1. **Section 1**: `twistedPrimeBase` (matching
   `PrimeRemainderWindowPrimeLayers.primeBase` with parameter `pairT d q`),
   positivity, evaluation `= j^(2 φ(q))` on `quadInertPrimeSelector`,
   `denominator_natEulerTable_congr`, `copModOnePrime_weight_le_modOnePrime`,
   unconditional `copModOnePrime_weight_mertens_upper` (and dyadic/geometric
   schedule corollaries), and `low_copModOne_of_low_modOne`.
2. **Section 2**: General **two-slope** (`(P_H, Q_H)` and `(P_S, Q_S)`)
   dyadic-Abel cancellation engine (`dyadic_abel_two_slope_mertens_le_remaining`
   and `dyadic_abel_two_slope_mertens_le_layers`), using `BinomialThree.binomial_three`
   to absorb additive slack `K_S` with factor `3^{K_S}` and `quadSlackShift K_H`
   to absorb `K_H` across all nodes while canceling both rational slopes identically.
3. **Section 3**: Specializations to `(copModOnePrimeSelector, quadSplitPrimeSelector,
   quadInertPrimeSelector)` and `twistedPrimeBase`:
   - `quadTwist_singleWindow_le_layers` (discharging `cover`, `up_H₀`, `up_S₁`,
     `low_S₀`, `hB_pos`, `hB_sel` unconditionally; requires only `low_H₁` on
     `modOnePrimeSelector`);
   - `quadTwist_geomShell_le_layers` (discharging `cover`, `B₀`, `B₁`, `up_H`,
     `up_S`, `hB_pos`, `hB_sel` unconditionally);
   - `quadTwist_twoSlope_dyadicAbel_le_layers` (discharging `cover`, `hB_pos`,
     `hB_sel` unconditionally at `m = phi q`).

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open FactorVector (subst_isP)
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open Primes (prime)
open ReciprocalWindow (width layer layerInput remaining product_layers)
open Totient (phi)
open Valuation (isP)
open WeightedSelection (base denominator weight selected)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.AnalyticNumberTheory.TwistedResidue (twistedResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_two_qw : Γ ⊢[PRAAx] le one two := le_succ_self one

private theorem one_le_mul_qw {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul ha hb)

private theorem one_le_add_left_qw {a : PTm n} (b : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (a + b) :=
  le_trans ha (le_add_right a b)

private theorem subst_twistedResidue_qw {m : ℕ} (σ : Fin n → PTm m) (d q j : PTm n) :
    Syn.subst σ (twistedResidue d q j) =
      twistedResidue (Syn.subst σ d) (Syn.subst σ q) (Syn.subst σ j) := by
  simp only [twistedResidue, subst_eqb, subst_inst2, rem, subst_ap2,
    PTm.subst_mul, PTm.subst_add, PTm.subst_monus, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_phi_qw {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (phi q) = phi (Syn.subst σ q) := by
  simp only [phi, subst_ap2]

private theorem congrTwistedResidue_qw {d d' q q' j j' : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ d') (hq : Γ ⊢[PRAAx] q ≐ q') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] twistedResidue d q j ≐ twistedResidue d' q' j' := by
  unfold twistedResidue
  exact congrMul
    (Common.congrEqb (congrAp2 remF hj hq) (congrAp2 remF (.eqRefl one) hq))
    (congrAdd (congrMonus (.eqRefl one) (congrInst2 GRH.quadP hj hd)) (congrInst2 GRH.quadM hj hd))

private theorem congrPhi_qw {q q' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] phi q ≐ phi q' :=
  congrAp2 (sumF Totient.totBody) hq hq

private theorem two_mul_eq_add_self_qw (a : PTm n) : Γ ⊢[PRAAx] two * a ≐ a + a := by ipra_ring

private theorem factor_one_le_qw (U G : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (WeightedSelection.factor U G) i z) := by
  simp only [WeightedSelection.factor, WeightedSelection.base, inst2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ]
  exact le_trans (Common.one_le_succ _) (le_add_right _ _)

private theorem weight_pos_qw {D : PRAModel} {x : D.V} (U G : PTm 2) (N z : PTm 1) :
    le one (weight U G N z) ∈ theory D x :=
  of_derivation .nil (by
    unfold weight
    refine prod_one_le_bounded (WeightedSelection.factor U G) z N ?_
    ipra_enter [_hi]
    exact factor_one_le_qw U G (var 0) (Syn.shift z))

private theorem abelShiftedPrefixPow_weight_pos_qw (F u : PTm 2) (E₀ S z_u z : PTm n) :
    Γ ⊢[PRAAx]
      le one (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u)))
        S (pairT (pairT E₀ one) (pairT z_u z))) := by
  let pref := abelShiftedPrefixPow (schedulePrefixWeight natEulerTable F u)
  ipra_induct S using [subst_le, subst_ap2, subst_pairT, one]
  · exact le_congr (.eqRefl one) (prod_zero pref _).eqSymm (le_refl one)
  · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT, one]
    ipra_scope k _ Δ shifting [E₀, z_u, z]
    let P' := pairT (pairT E₀' one) (pairT z_u' z')
    have hstep : Δ ⊢[PRAAx] le one (inst2 pref k P') :=
      le_congr (.eqRefl one)
        ((abelShiftedPrefixPow_at (schedulePrefixWeight natEulerTable F u) k E₀' one
            (pairT z_u' z')).eqTrans
          ((pw_one _).eqTrans (schedulePrefixWeight_at natEulerTable F u (succ k) z_u' z'))).eqSymm
        (prod_one_le_bounded (WeightedSelection.factor natEulerTable F) z'
          (inst2 u (succ k) z_u') (by
            ipra_enter [_hi]
            exact factor_one_le_qw natEulerTable F (var 0) (Syn.shift z')))
    exact le_congr (one_mul one) (prod_succ' pref k P').eqSymm
      (Common.mul_le_mul ih hstep)

-- ============================================================================
-- Section 1: `twistedPrimeBase` & `copModOnePrimeSelector` Mertens bridges
-- ============================================================================

/-- Prime-layer table matching `PrimeRemainderWindowPrimeLayers.primeBase`,
parameterized by `pairT d q` (`d = fstT (var 1)`, `q = sndT (var 1)`). -/
def twistedPrimeBase : PTm 2 :=
  pw (var 0) (phi (sndT (var 1)) * isP (var 0) * twistedResidue (fstT (var 1)) (sndT (var 1)) (var 0))

theorem twistedPrimeBase_at (d q j : PTm n) :
    Γ ⊢[PRAAx] inst2 twistedPrimeBase j (pairT d q) ≐
      pw j (phi q * isP j * twistedResidue d q j) := by
  have hsub : Syn.subst ![j, pairT d q] twistedPrimeBase =
      pw j (phi (sndT (pairT d q)) * isP j *
        twistedResidue (fstT (pairT d q)) (sndT (pairT d q)) j) := by
    change Syn.subst ![j, pairT d q]
        (pw (var 0) (phi (sndT (var 1)) * isP (var 0) *
          twistedResidue (fstT (var 1)) (sndT (var 1)) (var 0))) = _
    rw [show ∀ (b e : PTm 2), Syn.subst ![j, pairT d q] (pw b e) =
          pw (Syn.subst ![j, pairT d q] b) (Syn.subst ![j, pairT d q] e) from fun b e => by simp [pw],
      PTm.subst_mul, PTm.subst_mul, subst_phi_qw, subst_isP, subst_twistedResidue_qw]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT d q] twistedPrimeBase ≐ _
  rw [hsub]
  have hd := fst_pair (Γ := Γ) d q
  have hq := snd_pair (Γ := Γ) d q
  exact Combinatorics.BinomialTheorem.congrPw (.eqRefl j)
    (congrMul (congrMul (congrPhi_qw hq) (.eqRefl (isP j)))
      (congrTwistedResidue_qw hd hq (.eqRefl j)))

theorem twistedPrimeBase_pos (j z : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 twistedPrimeBase j z) := by
  have hsub : Syn.subst ![j, z] twistedPrimeBase =
      pw j (phi (sndT z) * isP j * twistedResidue (fstT z) (sndT z) j) := by
    change Syn.subst ![j, z]
        (pw (var 0) (phi (sndT (var 1)) * isP (var 0) *
          twistedResidue (fstT (var 1)) (sndT (var 1)) (var 0))) = _
    rw [show ∀ (b e : PTm 2), Syn.subst ![j, z] (pw b e) =
          pw (Syn.subst ![j, z] b) (Syn.subst ![j, z] e) from fun b e => by simp [pw],
      PTm.subst_mul, PTm.subst_mul, subst_phi_qw, subst_isP, subst_twistedResidue_qw]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] le one (Syn.subst ![j, z] twistedPrimeBase)
  rw [hsub]
  refine .orE (zero_or_succ j) ?_ ?_
  · have hzero : ((j ≐ zero) :: Γ) ⊢[PRAAx]
        pw j (phi (sndT z) * isP j * twistedResidue (fstT z) (sndT z) j) ≐ one :=
      (Combinatorics.BinomialTheorem.congrPw Prf.hyp0
        ((congrMul ((congrMul (.eqRefl _) ((Mobius.congrIsP Prf.hyp0).eqTrans Mobius.isP_zero)).eqTrans
          (mul_zero _)) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (pw_zero zero)
    exact le_congr (.eqRefl one) hzero.eqSymm (le_refl one)
  · exact pw_one_le (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred j))) _

theorem twistedPrimeBase_of_quadInert {d q j : PTm n}
    (hp : Γ ⊢[PRAAx] isP j ≐ one)
    (hrem : Γ ⊢[PRAAx] rem j q ≐ rem one q)
    (hg : Γ ⊢[PRAAx] gcd j d ≐ one)
    (hrb : Γ ⊢[PRAAx] rb d j ≐ zero) :
    Γ ⊢[PRAAx] inst2 twistedPrimeBase j (pairT d q) ≐ pw j (two * phi q) := by
  have hexp : Γ ⊢[PRAAx] phi q * isP j * twistedResidue d q j ≐ two * phi q :=
    (congrMul ((congrMul (.eqRefl (phi q)) hp).eqTrans (Common.mul_one_right (phi q)))
      (twistedResidue_of_quadInert hrem hg hrb)).eqTrans (mul_comm (phi q) two)
  exact (twistedPrimeBase_at d q j).eqTrans
    (Combinatorics.BinomialTheorem.congrPw (.eqRefl j) hexp)

theorem twistedPrimeBase_sel_lower_in_model {M : PRAModel} {x : M.V} (i d q : PTm 1)
    (hsel : selected M x quadInertPrimeSelector i (pairT d q)) :
    le (pw (succ (succ i)) (two * phi q))
       (inst2 twistedPrimeBase (succ (succ i)) (pairT d q)) ∈ theory M x := by
  rcases (selected_quadInertPrimeSelector_iff i d q).mp hsel with ⟨hp, hrem, hg, hrb⟩
  ipra_derive [hp, hrem, hg, hrb]
  exact le_congr (.eqRefl _) (twistedPrimeBase_of_quadInert hp hrem hg hrb).eqSymm (le_refl _)

theorem denominator_natEulerTable_congr (N₀ z₁ z₂ : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (base natEulerTable)) N₀ z₁ ≐
      ap2 (prodF (base natEulerTable)) N₀ z₂ :=
  prod_congr_bounded (base natEulerTable) (base natEulerTable) z₁ z₂ N₀
    (.allI (.impI ((base_natEulerTable_at (var 0) (Syn.shift z₁)).eqTrans
      (base_natEulerTable_at (var 0) (Syn.shift z₂)).eqSymm)))

theorem copModOnePrime_weight_le_modOnePrime (N₀ d q : PTm n) :
    Γ ⊢[PRAAx]
      le (ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector)) N₀ (pairT d q))
         (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N₀ q) := by
  ipra_induct N₀ using [subst_le, subst_ap2, subst_pairT]
  · exact le_congr
      (prod_zero (WeightedSelection.factor natEulerTable copModOnePrimeSelector) (pairT d q)).eqSymm
      (prod_zero (WeightedSelection.factor natEulerTable modOnePrimeSelector) q).eqSymm
      (le_refl one)
  · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT]
    ipra_scope i _ Δ shifting [d, q]
    have hfac : Δ ⊢[PRAAx]
        le (inst2 (WeightedSelection.factor natEulerTable copModOnePrimeSelector) i (pairT d' q'))
           (inst2 (WeightedSelection.factor natEulerTable modOnePrimeSelector) i q') := by
      simp only [WeightedSelection.factor, inst2, PTm.subst_add, subst_eqb, ConciseIPRA.PTm.subst_zero]
      have hb1 := base_natEulerTable_at (Γ := Δ) i (pairT d' q')
      have hb2 := base_natEulerTable_at (Γ := Δ) i q'
      refine le_congr (congrAdd hb1 (.eqRefl _)).eqSymm (congrAdd hb2 (.eqRefl _)).eqSymm ?_
      refine add_le_add_left (succ i) ?_
      change Δ ⊢[PRAAx]
        le (eqb (inst2 copModOnePrimeSelector i (pairT d' q')) zero)
           (eqb (inst2 modOnePrimeSelector i q') zero)
      rw [modOnePrimeSelector_at i q']
      refine .orE (Common.eqb_zero_or_one
        (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q') (rem one q'))) zero) ?_ ?_
      · have hne : ((eqb (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q') (rem one q'))) zero ≐ zero) :: Δ) ⊢[PRAAx]
            isP (succ (succ i)) * eqb (rem (succ (succ i)) q') (rem one q') ≐ zero := by
          refine .orE (Valuation.isP_01 (succ (succ i)))
            ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)) ?_
          refine .orE (Common.eqb_zero_or_one (rem (succ (succ i)) q') (rem one q'))
            ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)) ?_
          exact .botE _ (BoundedReflection.one_ne_zero _
            ((eqb_of_eq ((congrMonus (.eqRefl one)
              ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one))).eqTrans (monus_self one))).eqSymm.eqTrans Prf.hyp2))
        have hcop1 : ((eqb (monus one (isP (succ (succ i)) * eqb (rem (succ (succ i)) q') (rem one q'))) zero ≐ zero) :: Δ) ⊢[PRAAx]
            inst2 copModOnePrimeSelector i (pairT d' q') ≐ one :=
          (copModOnePrimeSelector_at i d' q').eqTrans
            ((congrMonus (.eqRefl one) ((congrMul hne (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (monus_zero one))
        exact le_congr
          ((Common.congrEqb hcop1 (.eqRefl zero)).eqTrans DiophantineNumberTheory.ResidueCharacter.eqb_one_zero).eqSymm
          Prf.hyp0.eqSymm (le_refl zero)
      · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.eqb_le_one _ _)
    exact le_congr
      (prod_succ' (WeightedSelection.factor natEulerTable copModOnePrimeSelector) i (pairT d' q')).eqSymm
      (prod_succ' (WeightedSelection.factor natEulerTable modOnePrimeSelector) i q').eqSymm
      (Common.mul_le_mul ih hfac)

/-- Unconditional `up_H` Mertens upper bound on `copModOnePrimeSelector` in pure embedded iPRA. -/
theorem copModOnePrime_weight_mertens_upper {N₀ L q d : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hN : Γ ⊢[PRAAx] le (two + N₀) (pw two L)) :
    Γ ⊢[PRAAx]
      le (pw (ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector)) N₀ (pairT d q)) (phi q))
         (modOneMertensConst q * L *
            pw (ap2 (prodF (base natEulerTable)) N₀ (pairT d q)) (phi q)) :=
  le_trans
    (pw_le_pw (phi q) (copModOnePrime_weight_le_modOnePrime N₀ d q))
    (le_congr (.eqRefl _)
      (congrMul (.eqRefl _)
        (Combinatorics.BinomialTheorem.congrPw (denominator_natEulerTable_congr N₀ q (pairT d q)) (.eqRefl (phi q))))
      (modOnePrime_weight_mertens_upper hq hL hN))

theorem copModOnePrime_dyadicSchedule_up_H {D : PRAModel} {x : D.V} {E₀ k q d : PTm 1}
    (hq : le one q ∈ theory D x) (hE₀ : le two E₀ ∈ theory D x) :
    le (pw (weight natEulerTable copModOnePrimeSelector (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (phi q))
       (modOneMertensConst q * (E₀ + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (phi q)) ∈ theory D x := by
  ipra_derive [hq, hE₀]
  exact copModOnePrime_weight_mertens_upper hq
    (le_trans one_le_two_qw (le_trans hE₀ (le_add_right E₀ k)))
    (le_congr (.eqRefl _) (two_add_dyadicEulerSchedule hE₀) (le_refl _))

theorem copModOnePrime_geomSchedule_up_H {D : PRAModel} {x : D.V} {E₀ R k q d : PTm 1}
    (hq : le one q ∈ theory D x) (hE₀ : le two E₀ ∈ theory D x) (hR : le two R ∈ theory D x) :
    le (pw (weight natEulerTable copModOnePrimeSelector (inst2 geomEulerSchedule k (pairT E₀ R)) (pairT d q)) (phi q))
       (modOneMertensConst q * (E₀ * pw R k) *
          pw (denominator natEulerTable (inst2 geomEulerSchedule k (pairT E₀ R)) (pairT d q)) (phi q)) ∈ theory D x := by
  ipra_derive [hq, hE₀, hR]
  exact copModOnePrime_weight_mertens_upper hq
    (one_le_mul_qw (le_trans one_le_two_qw hE₀) (pw_one_le (le_trans one_le_two_qw hR) k))
    (le_congr (.eqRefl _) (two_add_geomEulerSchedule hE₀ hR) (le_refl _))

theorem low_copModOne_of_low_modOne {N₀ L A d q : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (hlow : Γ ⊢[PRAAx]
      le (L * pw (ap2 (prodF (base natEulerTable)) N₀ q) (phi q))
         (A * pw (ap2 (prodF (WeightedSelection.factor natEulerTable modOnePrimeSelector)) N₀ q) (phi q))) :
    Γ ⊢[PRAAx]
      le (L * pw (ap2 (prodF (base natEulerTable)) N₀ (pairT d q)) (phi q))
         ((A * pw two (phi q)) *
            pw (ap2 (prodF (WeightedSelection.factor natEulerTable copModOnePrimeSelector)) N₀ (pairT d q)) (phi q)) := by
  have hpow := pw_le_pw (phi q) (modOnePrime_weight_le_two_mul_copModOne (N₀ := N₀) (q := q) hd)
  exact le_trans
    (le_congr
      (congrMul (.eqRefl L) (Combinatorics.BinomialTheorem.congrPw (denominator_natEulerTable_congr N₀ q (pairT d q)) (.eqRefl _)))
      (.eqRefl _) hlow)
    (le_congr (.eqRefl _)
      ((congrMul (.eqRefl A) (pw_mul_bases two _ (phi q))).eqTrans (mul_assoc A _ _).eqSymm)
      (mul_le_mul_left A hpow))

-- ============================================================================
-- Section 2: General two-slope dyadic-Abel cancellation engine
-- ============================================================================

/-- Elementary binomial shift bound: `(N + K)^N ≤ 3^K · N^N` for `1 ≤ N`. -/
theorem pow_add_const_le_three_pow_mul {N : PTm n} (K : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw (N + K) N) (pw (num 3) K * pw N N) := by
  have himp : Γ ⊢[PRAAx] le one N ⟶ le (pw (N + K) N) (pw (num 3) K * pw N N) := by
    ipra_induct K using [Fm.subst_imp, pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
      PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one]
    · refine .impI ?_
      exact le_congr
        (Combinatorics.BinomialTheorem.congrPw (add_zero N) (.eqRefl N)).eqSymm
        ((congrMul (pw_zero (num 3)) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
        (le_refl _)
    · ipra_step [ih] using [Fm.subst_imp, pw, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
        PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one]
      ipra_scope j _ Δ shifting [N]
      refine .impI ?_
      let Δ' := le one N' :: Δ
      have hih : Δ' ⊢[PRAAx] le (pw (N' + j) N') (pw (num 3) j * pw N' N') := ih.wk.impE Prf.hyp0
      have hb := BinomialThree.binomial_three (Γ := Δ') (N' + j)
      have hstep : Δ' ⊢[PRAAx] le (pw (succ (N' + j)) N') (num 3 * pw (N' + j) N') := by
        have hpos : Δ' ⊢[PRAAx] le one (pw (N' + j) j) :=
          pw_one_le (one_le_add_left_qw j Prf.hyp0) j
        have hbase_le : Δ' ⊢[PRAAx]
            le (pw (N' + j) j * pw (succ (N' + j)) N') (pw (succ (N' + j)) (N' + j)) :=
          le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add (succ (N' + j)) N' j).eqSymm)
            (mul_le_mul_right _ (pw_le_pw j (le_succ_self (N' + j))))
        exact Common.mul_cancel_le hpos
          (le_congr (.eqRefl _)
            ((congrMul (.eqRefl (num 3)) ((pw_add (N' + j) N' j).eqTrans (mul_comm _ _))).eqTrans
              (mul_left_comm_qw (num 3) (pw (N' + j) j) (pw (N' + j) N')))
            (le_trans hbase_le hb))
      exact le_trans
        (le_congr (Combinatorics.BinomialTheorem.congrPw (add_succ N' j).eqSymm (.eqRefl N')) (.eqRefl _) hstep)
        (le_congr (.eqRefl _)
          ((mul_assoc (num 3) (pw (num 3) j) (pw N' N')).eqSymm.eqTrans
            (congrMul ((mul_comm (num 3) _).eqTrans (pw_succ (num 3) j).eqSymm) (.eqRefl _)))
          (mul_le_mul_left (num 3) hih))
  exact himp.impE hN
where
  mul_left_comm_qw {m : ℕ} {Δ : List (Fm PTm m)} (a b c : PTm m) : Δ ⊢[PRAAx] a * (b * c) ≐ b * (a * c) :=
    (mul_assoc a b c).eqSymm.eqTrans ((congrMul (mul_comm a b) (.eqRefl c)).eqTrans (mul_assoc b a c))

/-- Quadratic shift absorbing `K_H` into the linear factor `(E + K_H)^2 ≤ E · (E + 2 K_H + K_H^2)`. -/
def quadSlackShift (K_H : PTm n) : PTm n := two * K_H + K_H * K_H

theorem sq_add_le_mul_quadSlackShift {E K_H : PTm n} (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le ((E + K_H) * (E + K_H)) (E * (E + quadSlackShift K_H)) := by
  have hL : Γ ⊢[PRAAx] (E + K_H) * (E + K_H) ≐ E * E + two * K_H * E + K_H * K_H := by ipra_ring
  have hR : Γ ⊢[PRAAx] E * (E + quadSlackShift K_H) ≐ E * E + two * K_H * E + K_H * K_H * E := by
    unfold quadSlackShift; ipra_ring
  exact le_congr hL.eqSymm hR.eqSymm
    (add_le_add_left (E * E + two * K_H * E)
      (le_congr (Common.mul_one_right (K_H * K_H)) (.eqRefl _) (mul_le_mul_left (K_H * K_H) hE)))

/-- Error base for the two-slope dyadic-Abel cancellation bound (independent of `P_H, Q_H, P_S, Q_S`). -/
def twoSlopeAbelError (E₀ S K_H K_S : PTm n) : PTm n :=
  pw (num 3) K_S * pw (succ (quadSlackShift K_H)) E₀ *
    pw (E₀ + S + quadSlackShift K_H) (quadSlackShift K_H)

theorem twoSlopeAbelError_ge_one (E₀ S K_H K_S : PTm n) (hE₀ : Γ ⊢[PRAAx] le one E₀) :
    Γ ⊢[PRAAx] le one (twoSlopeAbelError E₀ S K_H K_S) :=
  one_le_mul_qw
    (one_le_mul_qw (pw_one_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 3)) K_S)
      (pw_one_le (Common.one_le_succ _) E₀))
    (pw_one_le (one_le_add_left_qw (quadSlackShift K_H) (one_le_add_left_qw S hE₀)) _)

private theorem sq_ratio_lhs_eq (A B d m C w : PTm n) :
    Γ ⊢[PRAAx] (A * B * pw d m) * (A * B * pw d m) * (C * pw w (two * m)) ≐
      pw d (two * m) * ((A * A * C) * (B * B) * pw w (two * m)) := by
  ipra_pow_eq

private theorem sq_ratio_rhs_eq (Q w P L d m : PTm n) :
    Γ ⊢[PRAAx] (Q * pw w m) * (Q * pw w m) * (P * L * pw d (two * m)) ≐
      pw d (two * m) * ((Q * Q * P) * L * pw w (two * m)) := by
  ipra_pow_eq

private theorem add_right_comm_qw (a b c : PTm n) :
    Γ ⊢[PRAAx] a + b + c ≐ a + c + b := by
  ipra_ring

private theorem cancel_mid_factor_lhs (c E w : PTm n) :
    Γ ⊢[PRAAx] c * E * w ≐ E * (c * w) := by
  ipra_ring

private theorem cancel_mid_factor_rhs (c E L w : PTm n) :
    Γ ⊢[PRAAx] c * (E * L) * w ≐ E * (c * L * w) := by
  ipra_ring

private theorem pref_step_rearr_qw (a b c d e f : PTm n) :
    Γ ⊢[PRAAx] (a * d) * (b * e) * (c * f) ≐ (a * b * c) * (d * e * f) := by
  ipra_ring

private theorem two_slope_algebraic_cancel
    {wHS wS0 wH0 wSS prefH prefS prodL rem E₀ S K_H K_S P_H Q_H P_S Q_S m T : PTm n}
    (hmain : Γ ⊢[PRAAx]
      le (pw wHS ((E₀ + S) * (two * m * T)) * pw (pw wS0 E₀ * prefS) (two * m * T))
         (rem * pw wSS ((E₀ + S) * (two * m * T)) * pw (pw wH0 E₀ * prefH) (two * m * T)))
    (htop : Γ ⊢[PRAAx]
      le (P_H * P_H * Q_S * ((E₀ + S) * (E₀ + S)) * pw wSS (two * m))
         (Q_H * Q_H * P_S * (E₀ + S + K_S) * pw wHS (two * m)))
    (hbot0 : Γ ⊢[PRAAx]
      le (Q_H * Q_H * P_S * pw wH0 (two * m))
         (P_H * P_H * Q_S * (E₀ + quadSlackShift K_H) * pw wS0 (two * m)))
    (hpref : Γ ⊢[PRAAx]
      le (pw (Q_H * Q_H * P_S) S * pw prefH (two * m))
         (pw (P_H * P_H * Q_S) S * prodL * pw prefS (two * m)))
    (hwHS_pos : Γ ⊢[PRAAx] le one wHS)
    (hwS0_pos : Γ ⊢[PRAAx] le one wS0)
    (hprefS_pos : Γ ⊢[PRAAx] le one prefS)
    (hprodL_pos : Γ ⊢[PRAAx] le one prodL)
    (hPH : Γ ⊢[PRAAx] le one P_H) (hQH : Γ ⊢[PRAAx] le one Q_H)
    (hPS : Γ ⊢[PRAAx] le one P_S) (hQS : Γ ⊢[PRAAx] le one Q_S)
    (hE₀ : Γ ⊢[PRAAx] le two E₀)
    (hstirl : Γ ⊢[PRAAx]
      le (pw two (S * T) * pw (pw (E₀ + quadSlackShift K_H) E₀ * prodL) T)
         (pw (pw (succ (quadSlackShift K_H)) E₀ * pw (E₀ + S + quadSlackShift K_H) (quadSlackShift K_H)) T *
            pw (E₀ + S) ((E₀ + S) * T)))
    (hks : Γ ⊢[PRAAx] le (pw (E₀ + S + K_S) (E₀ + S)) (pw (num 3) K_S * pw (E₀ + S) (E₀ + S))) :
    Γ ⊢[PRAAx]
      le (pw two (S * T)) (pw (twoSlopeAbelError E₀ S K_H K_S) T * rem) := by
  let c₁ := P_H * P_H * Q_S
  let c₂ := Q_H * Q_H * P_S
  let Ks := quadSlackShift K_H
  let N := E₀ + S
  let hE1 : Γ ⊢[PRAAx] le one E₀ := le_trans one_le_two_qw hE₀
  let hc₁ : Γ ⊢[PRAAx] le one c₁ := one_le_mul_qw (one_le_mul_qw hPH hPH) hQS
  let hc₂ : Γ ⊢[PRAAx] le one c₂ := one_le_mul_qw (one_le_mul_qw hQH hQH) hPS
  let WH := pw wHS (N * (two * m * T))
  let PS := pw (pw wS0 E₀ * prefS) (two * m * T)
  let LS := pw N (N * T)
  let KS := pw (N + K_S) (N * T)
  let PL := pw (pw (E₀ + Ks) E₀ * prodL) T
  let C_fac := pw c₁ (N * T) * pw c₂ (N * T)
  have htop_p : Γ ⊢[PRAAx]
      le (pw c₁ (N * T) * pw N (two * (N * T)) * pw wSS (N * (two * m * T)))
         (pw c₂ (N * T) * KS * WH) :=
    le_congr
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        pw (c₁ * (N * N) * pw wSS (two * m)) (N * T) ≐
        pw c₁ (N * T) * pw N (two * (N * T)) * pw wSS (N * (two * m * T)))
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        pw (c₂ * (N + K_S) * pw wHS (two * m)) (N * T) ≐
        pw c₂ (N * T) * KS * WH)
      (pw_le_pw (N * T) htop)
  have hbot0_p : Γ ⊢[PRAAx]
      le (pw c₂ (E₀ * T) * pw wH0 (E₀ * (two * m * T)))
         (pw c₁ (E₀ * T) * pw (E₀ + Ks) (E₀ * T) * pw wS0 (E₀ * (two * m * T))) :=
    le_congr
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        pw (c₂ * pw wH0 (two * m)) (E₀ * T) ≐
        pw c₂ (E₀ * T) * pw wH0 (E₀ * (two * m * T)))
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        pw (c₁ * (E₀ + Ks) * pw wS0 (two * m)) (E₀ * T) ≐
        pw c₁ (E₀ * T) * pw (E₀ + Ks) (E₀ * T) * pw wS0 (E₀ * (two * m * T)))
      (pw_le_pw (E₀ * T) hbot0)
  have hpref_p : Γ ⊢[PRAAx]
      le (pw c₂ (S * T) * pw prefH (two * m * T))
         (pw c₁ (S * T) * pw prodL T * pw prefS (two * m * T)) :=
    le_congr
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        pw (pw c₂ S * pw prefH (two * m)) T ≐
        pw c₂ (S * T) * pw prefH (two * m * T))
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        pw (pw c₁ S * prodL * pw prefS (two * m)) T ≐
        pw c₁ (S * T) * pw prodL T * pw prefS (two * m * T))
      (pw_le_pw T hpref)
  have hbot_all : Γ ⊢[PRAAx]
      le (pw c₂ (N * T) * pw (pw wH0 E₀ * prefH) (two * m * T))
         (pw c₁ (N * T) * PL * PS) :=
    le_congr
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        (pw c₂ (E₀ * T) * pw wH0 (E₀ * (two * m * T))) *
          (pw c₂ (S * T) * pw prefH (two * m * T)) ≐
        pw c₂ (N * T) * pw (pw wH0 E₀ * prefH) (two * m * T))
      (by ipra_pow_eq : Γ ⊢[PRAAx]
        (pw c₁ (E₀ * T) * pw (E₀ + Ks) (E₀ * T) * pw wS0 (E₀ * (two * m * T))) *
          (pw c₁ (S * T) * pw prodL T * pw prefS (two * m * T)) ≐
        pw c₁ (N * T) * PL * PS)
      (Common.mul_le_mul hbot0_p hpref_p)
  have hstep1 := mul_le_mul_left (pw c₁ (N * T) * pw c₂ (N * T) * pw N (two * (N * T))) hmain
  have hstep2 := le_trans hstep1
    (le_congr
      (by ipra_ring : Γ ⊢[PRAAx]
        (pw c₁ (N * T) * pw c₂ (N * T) * pw N (two * (N * T))) *
          (rem * pw wSS (N * (two * m * T)) * pw (pw wH0 E₀ * prefH) (two * m * T)) ≐
        rem * ((pw c₁ (N * T) * pw N (two * (N * T)) * pw wSS (N * (two * m * T))) *
          (pw c₂ (N * T) * pw (pw wH0 E₀ * prefH) (two * m * T)))).eqSymm
      (.eqRefl _)
      (mul_le_mul_left rem (Common.mul_le_mul htop_p hbot_all)))
  have hW_pos : Γ ⊢[PRAAx] le one (WH * PS) :=
    one_le_mul_qw (pw_one_le hwHS_pos _)
      (pw_one_le (one_le_mul_qw (pw_one_le hwS0_pos E₀) hprefS_pos) _)
  have hC_pos : Γ ⊢[PRAAx] le one (C_fac * (WH * PS)) :=
    one_le_mul_qw (one_le_mul_qw (pw_one_le hc₁ _) (pw_one_le hc₂ _)) hW_pos
  have hcancel1 : Γ ⊢[PRAAx] le (LS * LS) (KS * PL * rem) :=
    Common.mul_cancel_le hC_pos
      (le_congr
        (by ipra_pow_eq : Γ ⊢[PRAAx]
          (pw c₁ (N * T) * pw c₂ (N * T) * pw N (two * (N * T))) * (WH * PS) ≐
          (C_fac * (WH * PS)) * (LS * LS))
        (by ipra_pow_eq : Γ ⊢[PRAAx]
          rem * ((pw c₂ (N * T) * KS * WH) * (pw c₁ (N * T) * PL * PS)) ≐
          (C_fac * (WH * PS)) * (KS * PL * rem))
        hstep2)
  have hks_p : Γ ⊢[PRAAx] le KS (pw (pw (num 3) K_S) T * LS) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw T hks)
  have hLS_le : Γ ⊢[PRAAx] le LS (pw (pw (num 3) K_S) T * PL * rem) :=
    Common.mul_cancel_le (pw_one_le (one_le_add_left_qw S hE1) _)
      (le_congr
        (.eqRefl (LS * LS))
        (by ipra_ring : Γ ⊢[PRAAx] (pw (pw (num 3) K_S) T * LS) * PL * rem ≐
          LS * (pw (pw (num 3) K_S) T * PL * rem))
        (le_trans hcancel1 (mul_le_mul_right rem (mul_le_mul_right PL hks_p))))
  have hLSPL_pos : Γ ⊢[PRAAx] le one (LS * PL) :=
    one_le_mul_qw (pw_one_le (one_le_add_left_qw S hE1) _)
      (pw_one_le (one_le_mul_qw (pw_one_le (one_le_add_left_qw Ks hE1) E₀) hprodL_pos) T)
  exact Common.mul_cancel_le hLSPL_pos
    (le_congr
      (by ipra_ring : Γ ⊢[PRAAx] pw two (S * T) * PL * LS ≐ (LS * PL) * pw two (S * T))
      (by unfold twoSlopeAbelError; ipra_pow_eq : Γ ⊢[PRAAx]
        (pw (pw (succ Ks) E₀ * pw (N + Ks) Ks) T * LS) * (pw (pw (num 3) K_S) T * PL * rem) ≐
        (LS * PL) * (pw (twoSlopeAbelError E₀ S K_H K_S) T * rem))
      (Common.mul_le_mul hstirl hLS_le))

private theorem prod_linearShiftSeq_quad_pos (E₀ K_H S : PTm n) (hE₀ : Γ ⊢[PRAAx] le one E₀) :
    Γ ⊢[PRAAx] le one (ap2 (prodF linearShiftSeq) S (E₀ + quadSlackShift K_H)) :=
  le_trans
    (pw_one_le (one_le_add_left_qw (quadSlackShift K_H) hE₀) S)
    (pw_le_prod_linearShiftSeq (E₀ + quadSlackShift K_H) S)

private theorem abel_shifted_one_pow_le {E₀ S K₀ T : PTm n} (hE₀ : Γ ⊢[PRAAx] le one E₀) :
    Γ ⊢[PRAAx]
      le (pw two (S * T) * pw (pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) T)
         (pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T * pw (E₀ + S) ((E₀ + S) * T)) := by
  have h0 : Γ ⊢[PRAAx]
      le (pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀))
         (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (E₀ + S) (E₀ + S)) :=
    le_congr
      (congrMul
        (congrMul (.eqRefl (pw two S))
          (Combinatorics.BinomialTheorem.congrPw (one_mul (E₀ + K₀)) (.eqRefl E₀)))
        ((prod_scaledLinearShiftSeq_eq one (E₀ + K₀) S).eqTrans
          ((congrMul (pw_base_one S) (.eqRefl _)).eqTrans (one_mul _))))
      (congrMul (.eqRefl (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀))
        (Combinatorics.BinomialTheorem.congrPw (one_mul (E₀ + S)) (.eqRefl (E₀ + S))))
      (abel_shifted_linear_ratio_exp_lower one S K₀ hE₀)
  exact le_congr
    (by ipra_pow_eq : Γ ⊢[PRAAx]
      pw (pw two S * pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) T ≐
      pw two (S * T) * pw (pw (E₀ + K₀) E₀ * ap2 (prodF linearShiftSeq) S (E₀ + K₀)) T)
    (by ipra_pow_eq : Γ ⊢[PRAAx]
      pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀ * pw (E₀ + S) (E₀ + S)) T ≐
      pw (pw (succ K₀) E₀ * pw (E₀ + S + K₀) K₀) T * pw (E₀ + S) ((E₀ + S) * T))
    (pw_le_pw T h0)

/-- **Two-slope dyadic-Abel cancellation bound into `remaining`**:
handles distinct rational slopes `P_H / Q_H` (for `H`) and `P_S / Q_S` (for `Sel`)
and distinct additive Mertens slacks `K_H`, `K_S`, canceling both rational slopes
completely with error `twoSlopeAbelError E₀ S K_H K_S^T`. -/
theorem dyadic_abel_two_slope_mertens_le_remaining {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S K_H K_S P_H Q_H P_S Q_S z w m T : PTm 1}
    (hx : le one X ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hPH : le one P_H ∈ theory D x) (hQH : le one Q_H ∈ theory D x)
    (hPS : le one P_S ∈ theory D x) (hQS : le one Q_S ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H_top : le (P_H * (E₀ + S) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) m)
      (Q_H * pw (weight natEulerTable H (inst2 dyadicEulerSchedule S E₀) z) m) ∈ theory D x)
    (up_H_node : ∀ k, le k S ∈ theory D x →
      le (Q_H * pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (P_H * (E₀ + K_H + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m) ∈ theory D x)
    (up_S_top : le (Q_S * pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule S E₀) z) (two * m))
      (P_S * (E₀ + S + K_S) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) (two * m)) ∈ theory D x)
    (low_S_node : ∀ k, le k S ∈ theory D x →
      le (P_S * (E₀ + k) *
            pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (Q_S * pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (S * T))
      (pw (twoSlopeAbelError E₀ S K_H K_S) T * remaining B X Y X w) ∈ theory D x := by
  let u := dyadicEulerSchedule
  let Ks := quadSlackShift K_H
  let P := pairT (pairT E₀ one) (pairT E₀ z)
  let wH := fun k => weight natEulerTable H (inst2 u k E₀) z
  let wS := fun k => weight natEulerTable Sel (inst2 u k E₀) z
  let dE := fun k => denominator natEulerTable (inst2 u k E₀) z
  let prefH := ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) S P
  let prefS := ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) S P
  let prodL := ap2 (prodF linearShiftSeq) S (E₀ + Ks)
  let c₁ := P_H * P_H * Q_S
  let c₂ := Q_H * Q_H * P_S
  have hmain := dyadic_abel_complementary_le_remaining H Sel G B hx hE₀ hSY hT cover hB_pos hB_sel
  have htop : le (c₁ * ((E₀ + S) * (E₀ + S)) * pw (wS S) (two * m))
      (c₂ * (E₀ + S + K_S) * pw (wH S) (two * m)) ∈ theory D x := by
    have hdS_pos : le one (pw (dE S) (two * m)) ∈ theory D x :=
      of_derivation .nil (pw_one_le (prod_one_le_bounded (base natEulerTable) z (inst2 u S E₀) (by
        ipra_enter [_hi]
        exact le_congr (.eqRefl one) (base_natEulerTable_at (var 0) (Syn.shift z)).eqSymm (Common.one_le_succ _))) _)
    ipra_derive [low_H_top, up_S_top, hdS_pos]
    exact Common.mul_cancel_le hdS_pos
      (le_congr
        (sq_ratio_lhs_eq P_H (E₀ + S) (dE S) m Q_S (wS S))
        (sq_ratio_rhs_eq Q_H (wH S) P_S (E₀ + S + K_S) (dE S) m)
        (Common.mul_le_mul (Common.mul_le_mul low_H_top low_H_top) up_S_top))
  have h0S : le zero S ∈ theory D x := of_derivation .nil (zero_le S)
  -- Base node ratio at `k = 0` (after canceling `E₀`).
  have hbot0 : le (c₂ * pw (wH zero) (two * m))
      (c₁ * (E₀ + Ks) * pw (wS zero) (two * m)) ∈ theory D x := by
    have hu0 := up_H_node zero h0S
    have hl0 := low_S_node zero h0S
    have hd0_pos : le one (pw (dE zero) (two * m)) ∈ theory D x :=
      of_derivation .nil (pw_one_le (prod_one_le_bounded (base natEulerTable) z (inst2 u zero E₀) (by
        ipra_enter [_hi]; exact le_congr (.eqRefl one) (base_natEulerTable_at (var 0) (Syn.shift z)).eqSymm (Common.one_le_succ _))) _)
    ipra_derive [hu0, hl0, hd0_pos, hE₀]
    have hu2 := Common.mul_le_mul
      (le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl P_H) (add_zero (E₀ + K_H))) (.eqRefl _)) hu0)
      (le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl P_H) (add_zero (E₀ + K_H))) (.eqRefl _)) hu0)
    have hl0' := le_congr (congrMul (congrMul (.eqRefl P_S) (add_zero E₀)) (.eqRefl _)) (.eqRefl _) hl0
    have h0' := Common.mul_cancel_le hd0_pos
      (le_congr
        (sq_ratio_rhs_eq Q_H (wH zero) P_S E₀ (dE zero) m)
        (sq_ratio_lhs_eq P_H (E₀ + K_H) (dE zero) m Q_S (wS zero))
        (Common.mul_le_mul hu2 hl0'))
    exact Common.mul_cancel_le (le_trans one_le_two_qw hE₀)
      (le_congr
        (cancel_mid_factor_lhs c₂ E₀ (pw (wH zero) (two * m)))
        (cancel_mid_factor_rhs c₁ E₀ (E₀ + Ks) (pw (wS zero) (two * m)))
        (le_trans h0' (mul_le_mul_right _
          (mul_le_mul_left c₁ (sq_add_le_mul_quadSlackShift (le_trans one_le_two_qw hE₀))))))
  -- Prefix product ratio over `1 ≤ k ≤ S` by `term_induction_upto`.
  let ψ : Fm PTm 2 :=
    le (pw (Syn.shift c₂) (var 0) *
          pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) (var 0) (Syn.shift P))
            (Syn.shift (two * m)))
       (pw (Syn.shift c₁) (var 0) * ap2 (prodF linearShiftSeq) (var 0) (Syn.shift (E₀ + Ks)) *
          pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable Sel u))) (var 0) (Syn.shift P))
            (Syn.shift (two * m)))
  have hpref : le (pw c₂ S * pw prefH (two * m))
      (pw c₁ S * prodL * pw prefS (two * m)) ∈ theory D x := by
    have hacc := term_induction_upto D x ψ trivial S
      (by
        simp only [ψ, subst_le, subst_ap2, PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var,
          Syn.inst_zero]
        exact of_derivation .nil (le_congr
          ((congrMul (pw_zero c₂)
            ((Combinatorics.BinomialTheorem.congrPw (prod_zero _ P) (.eqRefl _)).eqTrans (pw_base_one _))).eqTrans
            (one_mul one)).eqSymm
          ((congrMul (congrMul (pw_zero c₁) (prod_zero linearShiftSeq (E₀ + Ks)))
            ((Combinatorics.BinomialTheorem.congrPw (prod_zero _ P) (.eqRefl _)).eqTrans (pw_base_one _))).eqTrans
            ((congrMul (one_mul one) (.eqRefl one)).eqTrans (one_mul one))).eqSymm
          (le_refl one)))
      (fun k hk ih => by
        simp only [ψ, subst_le, subst_ap2, PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var,
          Syn.inst_zero] at ih ⊢
        have huk := up_H_node (succ k) hk
        have hlk := low_S_node (succ k) hk
        have hdk_pos : le one (pw (dE (succ k)) (two * m)) ∈ theory D x :=
          of_derivation .nil (pw_one_le (prod_one_le_bounded (base natEulerTable) z (inst2 u (succ k) E₀) (by
            ipra_enter [_hi]; exact le_congr (.eqRefl one) (base_natEulerTable_at (var 0) (Syn.shift z)).eqSymm (Common.one_le_succ _))) _)
        have hnode : le (c₂ * (E₀ + succ k) * pw (wH (succ k)) (two * m))
            (c₁ * ((E₀ + succ k + K_H) * (E₀ + succ k + K_H)) * pw (wS (succ k)) (two * m)) ∈ theory D x := by
          ipra_derive [huk, hlk, hdk_pos]
          have huk' := le_congr (.eqRefl _)
            (congrMul (congrMul (.eqRefl P_H) (add_right_comm_qw E₀ K_H (succ k))) (.eqRefl _)) huk
          exact Common.mul_cancel_le hdk_pos
            (le_congr
              (sq_ratio_rhs_eq Q_H (wH (succ k)) P_S (E₀ + succ k) (dE (succ k)) m)
              (sq_ratio_lhs_eq P_H (E₀ + succ k + K_H) (dE (succ k)) m Q_S (wS (succ k)))
              (Common.mul_le_mul (Common.mul_le_mul huk' huk') hlk))
        have hsqk : le ((E₀ + succ k + K_H) * (E₀ + succ k + K_H))
            ((E₀ + succ k) * (E₀ + Ks + succ k)) ∈ theory D x := by
          ipra_derive [hE₀]
          exact le_congr (.eqRefl _)
            (congrMul (.eqRefl (E₀ + succ k)) (add_right_comm_qw E₀ (succ k) Ks))
            (sq_add_le_mul_quadSlackShift (one_le_add_left_qw (succ k) (le_trans one_le_two_qw hE₀)))
        have hnode' : le (c₂ * pw (wH (succ k)) (two * m))
            (c₁ * (E₀ + Ks + succ k) * pw (wS (succ k)) (two * m)) ∈ theory D x := by
          ipra_derive [hnode, hsqk, hE₀]
          exact Common.mul_cancel_le (one_le_add_left_qw (succ k) (le_trans one_le_two_qw hE₀))
            (le_congr
              (cancel_mid_factor_lhs c₂ (E₀ + succ k) (pw (wH (succ k)) (two * m)))
              (cancel_mid_factor_rhs c₁ (E₀ + succ k) (E₀ + Ks + succ k) (pw (wS (succ k)) (two * m)))
              (le_trans hnode (mul_le_mul_right _ (mul_le_mul_left c₁ hsqk))))
        ipra_derive [ih, hnode']
        exact le_congr
          ((by ipra_ring : _ ⊢[PRAAx]
              (pw c₂ k *
                pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) k P) (two * m)) *
              (c₂ * pw (wH (succ k)) (two * m)) ≐
              (pw c₂ k * c₂) *
                (pw (ap2 (prodF (abelShiftedPrefixPow (schedulePrefixWeight natEulerTable H u))) k P) (two * m) *
                  pw (wH (succ k)) (two * m))).eqTrans
            (congrMul (pw_succ c₂ k).eqSymm
              ((pw_mul_bases _ _ (two * m)).eqSymm.eqTrans
                (Combinatorics.BinomialTheorem.congrPw
                  ((prod_succ' _ k P).eqTrans
                    (congrMul (.eqRefl _)
                      ((abelShiftedPrefixPow_at _ k E₀ one (pairT E₀ z)).eqTrans
                        ((pw_one _).eqTrans (schedulePrefixWeight_at natEulerTable H u (succ k) E₀ z))))).eqSymm
                  (.eqRefl (two * m))))))
          ((pref_step_rearr_qw _ _ _ _ _ _).eqSymm.eqTrans
            (congrMul (congrMul (pw_succ c₁ k).eqSymm
              ((prod_succ' linearShiftSeq k (E₀ + Ks)).eqTrans (congrMul (.eqRefl _) (linearShiftSeq_at k (E₀ + Ks)))).eqSymm)
              ((pw_mul_bases _ _ (two * m)).eqSymm.eqTrans
                (Combinatorics.BinomialTheorem.congrPw
                  ((prod_succ' _ k P).eqTrans
                    (congrMul (.eqRefl _)
                      ((abelShiftedPrefixPow_at _ k E₀ one (pairT E₀ z)).eqTrans
                        ((pw_one _).eqTrans (schedulePrefixWeight_at natEulerTable Sel u (succ k) E₀ z))))).eqSymm
                  (.eqRefl (two * m))))))
          (Common.mul_le_mul ih hnode'))
    simpa only [ψ, subst_le, subst_ap2, PTm.subst_mul, pw, Syn.subst_inst_shift, Syn.subst_var,
      Syn.inst_zero, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hacc
  have hwHS_pos := weight_pos_qw (D := D) (x := x) natEulerTable H (inst2 u S E₀) z
  have hwS0_pos := weight_pos_qw (D := D) (x := x) natEulerTable Sel (inst2 u zero E₀) z
  have hprefS_pos : le one prefS ∈ theory D x :=
    of_derivation .nil (abelShiftedPrefixPow_weight_pos_qw Sel u E₀ S E₀ z)
  have hprodL_pos : le one prodL ∈ theory D x := by
    ipra_derive [hE₀]; exact prod_linearShiftSeq_quad_pos E₀ K_H S (le_trans one_le_two_qw hE₀)
  ipra_derive [hmain, htop, hbot0, hpref, hwHS_pos, hwS0_pos, hprefS_pos, hprodL_pos, hPH, hQH, hPS, hQS, hE₀]
  exact two_slope_algebraic_cancel hmain htop hbot0 hpref
    hwHS_pos hwS0_pos hprefS_pos hprodL_pos hPH hQH hPS hQS hE₀
    (abel_shifted_one_pow_le (le_trans one_le_two_qw hE₀))
    (pow_add_const_le_three_pow_mul K_S (one_le_add_left_qw S (le_trans one_le_two_qw hE₀)))

/-- Layer-product form of `dyadic_abel_two_slope_mertens_le_remaining`. -/
theorem dyadic_abel_two_slope_mertens_le_layers {D : PRAModel} {x : D.V}
    (H Sel G B : PTm 2) {X Y E₀ S K_H K_S P_H Q_H P_S Q_S z w m T : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hPH : le one P_H ∈ theory D x) (hQH : le one Q_H ∈ theory D x)
    (hPS : le one P_S ∈ theory D x) (hQS : le one Q_S ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (cover : ∀ k, lt k S ∈ theory D x →
      ∀ i, lt i (inst2 dyadicEulerSchedule (succ k) E₀) ∈ theory D x →
        le (inst2 dyadicEulerSchedule k E₀) i ∈ theory D x →
        selected D x H i z → selected D x Sel i z ∨ selected D x G i z)
    (low_H_top : le (P_H * (E₀ + S) * pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) m)
      (Q_H * pw (weight natEulerTable H (inst2 dyadicEulerSchedule S E₀) z) m) ∈ theory D x)
    (up_H_node : ∀ k, le k S ∈ theory D x →
      le (Q_H * pw (weight natEulerTable H (inst2 dyadicEulerSchedule k E₀) z) m)
        (P_H * (E₀ + K_H + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) m) ∈ theory D x)
    (up_S_top : le (Q_S * pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule S E₀) z) (two * m))
      (P_S * (E₀ + S + K_S) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) z) (two * m)) ∈ theory D x)
    (low_S_node : ∀ k, le k S ∈ theory D x →
      le (P_S * (E₀ + k) *
            pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) z) (two * m))
        (Q_S * pw (weight natEulerTable Sel (inst2 dyadicEulerSchedule k E₀) z) (two * m)) ∈ theory D x)
    (hB_pos : ∀ j, lt j (succ Y) ∈ theory D x → le one (inst2 B j w) ∈ theory D x)
    (hB_sel : ∀ i, lt i (inst2 dyadicEulerSchedule S E₀) ∈ theory D x → selected D x G i z →
      le (pw (succ (succ i)) (two * m)) (inst2 B (succ (succ i)) w) ∈ theory D x) :
    le (pw two (S * T))
      (pw (twoSlopeAbelError E₀ S K_H K_S) T *
        ap2 (prodF (layer B)) (monus Y X) (layerInput X Y w)) ∈ theory D x := by
  have hrem := dyadic_abel_two_slope_mertens_le_remaining H Sel G B
    hx hE₀ hPH hQH hPS hQS hSY hT cover low_H_top up_H_node up_S_top low_S_node hB_pos hB_sel
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (product_layers B X Y w hx hxy)) hrem

-- ============================================================================
-- Section 3: Quadratic-twist specializations into `layer twistedPrimeBase`
-- ============================================================================

/-- **Single-window quadratic-twist layer bound**:
discharges `cover`, `up_H₀`, `up_S₁`, `low_S₀`, `hB_pos`, and `hB_sel`
unconditionally, requiring only `low_H₁` on `modOnePrimeSelector` at `N₁ = 2^{E₁} ∸ 2`. -/
theorem quadTwist_singleWindow_le_layers {D : PRAModel} {x : D.V}
    {X Y E₀ E₁ M q d A₁ : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hA₁ : le one A₁ ∈ theory D x)
    (hdoub : le (two * ((A₁ * pw two (phi q)) * (A₁ * pw two (phi q)) *
        modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
      E₁ ∈ theory D x)
    (low_H₁ : le (E₁ * pw (denominator natEulerTable (inst2 dyadicEulerSchedule zero E₁) q) (phi q))
      (A₁ * pw (weight natEulerTable modOnePrimeSelector (inst2 dyadicEulerSchedule zero E₁) q) (phi q))
      ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  let N₀ := inst2 dyadicEulerSchedule zero E₀
  let N₁ := inst2 dyadicEulerSchedule zero E₁
  let z := pairT d q
  let A₁' := A₁ * pw two (phi q)
  have hE₁ : le two E₁ ∈ theory D x := by ipra_derive [hE₀, hE₀₁]; exact le_trans hE₀ hE₀₁
  have hcut : le N₀ N₁ ∈ theory D x := by
    ipra_derive [hE₀, hE₁, hE₀₁]
    have hpow : [le two E₀, le two E₁, le E₀ E₁] ⊢[PRAAx]
        le (two + N₀) (two + N₁) :=
      le_congr
        ((two_add_dyadicEulerSchedule (k := zero) hE₀).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₀))).eqSymm
        ((two_add_dyadicEulerSchedule (k := zero) hE₁).eqTrans
          (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₁))).eqSymm
        (pw_le_pw_exp one_le_two_qw hE₀₁)
    exact le_of_add_le_add_right (le_congr (add_comm two N₀) (add_comm two N₁) hpow)
  have h1M' : le (two + N₁) (succ M) ∈ theory D x := by
    ipra_derive [hE₁, h1M]
    exact le_congr
      ((two_add_dyadicEulerSchedule (k := zero) hE₁).eqTrans
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₁))).eqSymm
      (.eqRefl _) h1M
  have hX₀ : le one (monus (pw two (pred E₀)) one) ∈ theory D x := by
    ipra_derive [hE₀]
    exact le_congr (.eqRefl one)
      ((dyadicShellHalf_at zero E₀ X Y).eqTrans
        (congrMonus (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrPred (add_zero E₀))) (.eqRefl one)))
      (dyadicShellHalf_pos hE₀)
  have hlarge : le (two * monus (pw two (pred E₀)) one) (succ N₀) ∈ theory D x := by
    ipra_derive [hE₀]
    exact le_congr
      (congrMul (.eqRefl two)
        ((dyadicShellHalf_at zero E₀ X Y).eqTrans
          (congrMonus (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (congrPred (add_zero E₀))) (.eqRefl one))))
      (.eqRefl _)
      (dyadicShell_large_base hE₀)
  have hdyad : le (pw two E₀) (two + N₀) ∈ theory D x := by
    ipra_derive [hE₀]
    exact le_congr
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two)
        ((dyadicShellExp_at zero E₀ X Y).eqTrans (add_zero E₀)))
      (.eqRefl _)
      (dyadicShell_dyadic_floor hE₀)
  have hA₁' : le one A₁' ∈ theory D x := by
    ipra_derive [hA₁]; exact one_le_mul_qw hA₁ (pw_one_le one_le_two_qw (phi q))
  have hB₀ : le one (modOneMertensConst q) ∈ theory D x := by
    ipra_derive [hq]; exact modOneMertensConst_ge_one hq
  have hB₁ : le one (quadTwistMertensConst q d) ∈ theory D x := by
    ipra_derive [hq, hd]; exact quadTwistMertensConst_ge_one hq hd
  have hE₀_pos : le one E₀ ∈ theory D x := by ipra_derive [hE₀]; exact le_trans one_le_two_qw hE₀
  have hE₁_pos : le one E₁ ∈ theory D x := by ipra_derive [hE₁]; exact le_trans one_le_two_qw hE₁
  have hC_pos : le one (A₁' * A₁' * modOneMertensConst q * modOneMertensConst q * E₀ *
      quadTwistMertensConst q d * E₀) ∈ theory D x := by
    ipra_derive [hA₁', hB₀, hB₁, hE₀_pos]
    exact one_le_mul_qw (one_le_mul_qw (one_le_mul_qw (one_le_mul_qw
      (one_le_mul_qw (one_le_mul_qw hA₁' hA₁') hB₀) hB₀) hE₀_pos) hB₁) hE₀_pos
  have hlow_H₁ : le (E₁ * pw (denominator natEulerTable N₁ z) (phi q))
      (A₁' * pw (weight natEulerTable copModOnePrimeSelector N₁ z) (phi q)) ∈ theory D x := by
    ipra_derive [hd, low_H₁]; exact low_copModOne_of_low_modOne hd low_H₁
  have hup_H₀ : le (pw (weight natEulerTable copModOnePrimeSelector N₀ z) (phi q))
      (modOneMertensConst q * E₀ * pw (denominator natEulerTable N₀ z) (phi q)) ∈ theory D x := by
    have h := copModOnePrime_dyadicSchedule_up_H (D := D) (x := x) (E₀ := E₀) (k := zero) (d := d) hq hE₀
    ipra_derive [h]
    exact le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl _) (add_zero E₀)) (.eqRefl _)) h
  have hup_S₁ : le (pw (weight natEulerTable quadSplitPrimeSelector N₁ z) (two * phi q))
      (quadTwistMertensConst q d * E₁ * pw (denominator natEulerTable N₁ z) (two * phi q)) ∈ theory D x := by
    have h := quadSplitPrime_dyadicSchedule_up_S (D := D) (x := x) (E₀ := E₁) (k := zero) hq hd hodd hcop hE₁
    ipra_derive [h]
    exact le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl _) (add_zero E₁)) (.eqRefl _)) h
  have hlow_S₀ : le (E₀ * pw (denominator natEulerTable N₀ z) (two * phi q))
      (E₀ * pw (weight natEulerTable quadSplitPrimeSelector N₀ z) (two * phi q)) ∈ theory D x := by
    have hdle := WeightedSelection.denominator_le (D := D) (x := x) natEulerTable quadSplitPrimeSelector N₀ z
    ipra_derive [hdle]
    exact mul_le_mul_left E₀ (pw_le_pw (two * phi q) hdle)
  exact natEuler_complementary_doubling_le_layers_exact
    (H := copModOnePrimeSelector) (S := quadSplitPrimeSelector) (G := quadInertPrimeSelector)
    (B := twistedPrimeBase) (m := phi q)
    (A₀ := E₀) (A₁ := A₁') (B₀ := modOneMertensConst q) (B₁ := quadTwistMertensConst q d)
    hx hxy hcut h1M' hMY hX₀ hE₀_pos hE₁_pos hC_pos hdoub hlarge hdyad
    (fun i _ _ h => copModOne_covered_by_split_and_inert i d q h)
    hlow_H₁ hup_H₀ hup_S₁ hlow_S₀
    (fun j _ => of_derivation .nil (twistedPrimeBase_pos j z))
    (fun i _ _ hsel => twistedPrimeBase_sel_lower_in_model i d q hsel)

/-- **Geometric-shell quadratic-twist layer bound**:
discharges `cover`, `B₀ = modOneMertensConst q`, `B₁ = quadTwistMertensConst q d`,
`up_H`, `up_S`, `hB_pos`, and `hB_sel` unconditionally. -/
theorem quadTwist_geomShell_le_layers {D : PRAModel} {x : D.V}
    {X Y E₀ S A₀ A₁ q d : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hA₀ : le one A₀ ∈ theory D x) (hA₁ : le one A₁ ∈ theory D x)
    (hSY : le (pw two (E₀ * pw (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
      (succ Y) ∈ theory D x)
    (low_H : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k
                (pairT E₀ (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d))))
              (pairT d q)) (phi q))
         (A₁ * pw (weight natEulerTable copModOnePrimeSelector
              (inst2 geomEulerSchedule k
                (pairT E₀ (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d))))
              (pairT d q)) (phi q)) ∈ theory D x)
    (low_S : ∀ k, le k S ∈ theory D x →
      le ((E₀ * pw (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) k) *
            pw (denominator natEulerTable
              (inst2 geomEulerSchedule k
                (pairT E₀ (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d))))
              (pairT d q)) (two * phi q))
         (A₀ * pw (weight natEulerTable quadSplitPrimeSelector
              (inst2 geomEulerSchedule k
                (pairT E₀ (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d))))
              (pairT d q)) (two * phi q)) ∈ theory D x) :
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  let B₀ := modOneMertensConst q
  let B₁ := quadTwistMertensConst q d
  let R := autoGeomRatio A₀ A₁ B₀ B₁
  have hB₀ : le one B₀ ∈ theory D x := by ipra_derive [hq]; exact modOneMertensConst_ge_one hq
  have hB₁ : le one B₁ ∈ theory D x := by ipra_derive [hq, hd]; exact quadTwistMertensConst_ge_one hq hd
  have hR : le two R ∈ theory D x := by
    ipra_derive [hA₀, hA₁, hB₀, hB₁]; exact autoGeomRatio_ge_two hA₀ hA₁ hB₀ hB₁
  have hrem := geomShell_uniform_mertens_le_remaining
    copModOnePrimeSelector quadSplitPrimeSelector quadInertPrimeSelector twistedPrimeBase
    (z := pairT d q) (w := pairT d q) (m := phi q)
    hx hE₀ hA₀ hA₁ hB₀ hB₁ hSY
    (fun _ _ i _ _ h => copModOne_covered_by_split_and_inert i d q h)
    low_H
    (fun k _ => copModOnePrime_geomSchedule_up_H hq hE₀ hR)
    (fun k _ => quadSplitPrime_geomSchedule_up_S hq hd hodd hcop hE₀ hR)
    low_S
    (fun j _ => of_derivation .nil (twistedPrimeBase_pos j (pairT d q)))
    (fun i _ hsel => twistedPrimeBase_sel_lower_in_model i d q hsel)
  ipra_derive [hrem, hx, hxy]
  exact le_congr (.eqRefl _) (product_layers twistedPrimeBase X Y (pairT d q) hx hxy) hrem

/-- **Two-slope dyadic-Abel quadratic-twist layer bound** at `m = phi q`:
discharges `cover`, `hB_pos`, and `hB_sel` unconditionally. -/
theorem quadTwist_twoSlope_dyadicAbel_le_layers {D : PRAModel} {x : D.V}
    {X Y E₀ S K_H K_S P_H Q_H P_S Q_S q d T : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hPH : le one P_H ∈ theory D x) (hQH : le one Q_H ∈ theory D x)
    (hPS : le one P_S ∈ theory D x) (hQS : le one Q_S ∈ theory D x)
    (hSY : le (pw two (E₀ + S)) (succ Y) ∈ theory D x)
    (hT : ∀ k, lt k S ∈ theory D x →
      le T (inst2 dyadicShellHalf k (pairT E₀ (pairT X Y)) *
        width X Y (inst2 dyadicShellCap k (pairT E₀ (pairT X Y)))) ∈ theory D x)
    (low_H_top : le (P_H * (E₀ + S) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) (pairT d q)) (phi q))
      (Q_H * pw (weight natEulerTable copModOnePrimeSelector (inst2 dyadicEulerSchedule S E₀) (pairT d q)) (phi q))
      ∈ theory D x)
    (up_H_node : ∀ k, le k S ∈ theory D x →
      le (Q_H * pw (weight natEulerTable copModOnePrimeSelector (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (phi q))
        (P_H * (E₀ + K_H + k) *
          pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (phi q)) ∈ theory D x)
    (up_S_top : le (Q_S *
        pw (weight natEulerTable quadSplitPrimeSelector (inst2 dyadicEulerSchedule S E₀) (pairT d q)) (two * phi q))
      (P_S * (E₀ + S + K_S) *
        pw (denominator natEulerTable (inst2 dyadicEulerSchedule S E₀) (pairT d q)) (two * phi q)) ∈ theory D x)
    (low_S_node : ∀ k, le k S ∈ theory D x →
      le (P_S * (E₀ + k) *
            pw (denominator natEulerTable (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (two * phi q))
        (Q_S *
          pw (weight natEulerTable quadSplitPrimeSelector (inst2 dyadicEulerSchedule k E₀) (pairT d q)) (two * phi q))
        ∈ theory D x) :
    le (pw two (S * T))
      (pw (twoSlopeAbelError E₀ S K_H K_S) T *
        ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x :=
  dyadic_abel_two_slope_mertens_le_layers
    copModOnePrimeSelector quadSplitPrimeSelector quadInertPrimeSelector twistedPrimeBase
    (z := pairT d q) (w := pairT d q) (m := phi q)
    hx hxy hE₀ hPH hQH hPS hQS hSY hT
    (fun _ _ i _ _ h => copModOne_covered_by_split_and_inert i d q h)
    low_H_top up_H_node up_S_top low_S_node
    (fun j _ => of_derivation .nil (twistedPrimeBase_pos j (pairT d q)))
    (fun i _ hsel => twistedPrimeBase_sel_lower_in_model i d q hsel)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
