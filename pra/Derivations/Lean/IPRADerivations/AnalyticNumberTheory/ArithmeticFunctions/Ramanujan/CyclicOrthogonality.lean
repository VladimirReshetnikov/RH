import IPRADerivations.Algebra.FiniteAlgebra.CyclicPeriodEmbedding
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ProjectorCyclicAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RamanujanDilation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedDivisors

/-! # Subgroup-average algebra, cyclic hit count, and cyclic orthogonality modulo `E_{M*K}`

Continues `single_place_packets.md` (§"Irreducible factors and cyclic sums" and
§"Rational arithmetic for the packets") inside `Prf PRAAx`, with zero `GRH/` imports:

- **Section A — Subgroup-average algebra and period refinement**:
  - `subgroupAverage_one`: `H_1 = [0]` (`rationalBasis P zero`),
  - `subgroupAverage_mul_subgroupAverage`: `H_d * H_e ≐ H_{P / gcd(F, G)}` for `P = d·F = e·G`,
  - `embedVector_subgroupAverage`: `embedVector M K (subgroupAverage M d F) ≐ subgroupAverage (M * K) d (F * K)`,
  - `rationalProjector_annihilate_embedded_subgroup_left` / `_right`: `H_d * E_{M*K} ≐ 0` for `d ≥ 2`.
- **Section B — Exact cyclic hit count, cyclic averages, and cyclic orthogonality modulo `E_{M*K}`**:
  - `cyclicHitCount M a c = #{e < M | e·a ≡ c (mod M)}`, `cyclicSum`, and `cyclicAvg`,
  - `cyclicSum_at` and `cyclicAvg_at`,
  - `cyclicHitCount_eq`: `cyclicHitCount M a c ≐ amount (gcd a M) c`,
  - `cyclicHitCount_unit_mul`: invariance under multiplying `a` by a unit modulo `M`,
  - `cyclicAvg_eq_subgroupAverage`, `cyclicSum_eq_scale_cyclicAvg`, `embedVector_cyclicAvg`,
  - `cyclicAvg_mul_projector_dvd` / `_not_dvd` and `cyclicSum_mul_projector_dvd` / `_not_dvd`. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub rem_cancel_left rem_idem shiftedCount shifted_duality)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (pos_of_eq_mul coprime_quotients gcd_comm_one gauss dvd_of_eq' eq_of_dvd' dvd_trans')
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence (congruence_solvable)
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply represents subst_represents multiply_guard)
open RationalAlgebra (multiply_congr positive_product)
open RationalDivision (rationalEq_of_eq recode_eq_of_rationalEq)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)
open RationalRepresentations (represents_multiply)
open RationalSignedCommonDenominator (sum_normalize)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_congr)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private subgroupAverageBody from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector
open private embedBody from IPRADerivations.Algebra.FiniteAlgebra.CyclicPeriodEmbedding

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local substitution and arithmetic helpers -/

private theorem subst_rem {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_quo {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem subst_sumF_app {m k : ℕ} (σ : Fin m → PTm k) (f : PTm 2) (N x : PTm m) :
    Syn.subst σ (ap2 (sumF f) N x) = ap2 (sumF f) (Syn.subst σ N) (Syn.subst σ x) := by
  simp [subst_ap2]

private theorem pos_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le ha

private theorem mul_right_cancel_one {a b F : PTm n} (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] a * F ≐ b * F) :
    Γ ⊢[PRAAx] a ≐ b :=
  Combinatorics.BinomialIdentities.mul_cancel (pos_of_one_le hF)
    ((mul_comm F a).eqTrans (h.eqTrans (mul_comm b F)))

private theorem dvd_of_rem_eq_zero {a F : PTm n} (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] rem a F ≐ zero) :
    Γ ⊢[PRAAx] a ≐ F * quo a F :=
  (div_mod_at (x := a) (pos_of_one_le hF)).andE₁.eqTrans
    ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))

private theorem lt_of_mul_lt_mul_right {a b F : PTm n} (h : Γ ⊢[PRAAx] lt (a * F) (b * F)) :
    Γ ⊢[PRAAx] lt a b :=
  .orE (lt_or_le a b) Prf.hyp0
    (.botE _ (lt_irrefl (a * F) .bot (le_trans h.wk (mul_le_mul_right F Prf.hyp0))))

private theorem rem_mul_scale (a : PTm n) {M F : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] rem (a * F) (M * F) ≐ rem a M * F := by
  have hMF : Γ ⊢[PRAAx] le one (M * F) := positive_product hM hF
  have ha := (div_mod_at (x := a) (pos_of_one_le hM)).andE₁
  have hrem := (div_mod_at (x := a) (pos_of_one_le hM)).andE₂
  have hdecomp : Γ ⊢[PRAAx] a * F ≐ (M * F) * quo a M + rem a M * F :=
    (congrMul ha (.eqRefl F)).eqTrans (by ipra_ring)
  have hlt : Γ ⊢[PRAAx] lt (rem a M * F) (M * F) := by
    have h1 : Γ ⊢[PRAAx] succ (rem a M) * F ≐ rem a M * F + F := by ipra_ring
    have h2 : Γ ⊢[PRAAx] le (succ (rem a M) * F) (M * F) := mul_le_mul_right F hrem
    have h3 : Γ ⊢[PRAAx] le (rem a M * F + one) (rem a M * F + F) :=
      add_le_add_left (rem a M * F) hF
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) h3) (le_congr h1 (.eqRefl _) h2)
  exact (div_mod_unique_at (pos_of_one_le hMF) hdecomp hlt).andE₂

private theorem gcd_unit_mul_left {u a M : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] gcd (u * a) M ≐ gcd a M := by
  have hMp := pos_of_one_le hM
  have hg1 := Gcd.gcd_dvd_all (Γ := Γ) (u * a) M
  have hg2 := Gcd.gcd_dvd_all (Γ := Γ) a M
  have hpos1 : Γ ⊢[PRAAx] gcd (u * a) M ≐ succ (pred (gcd (u * a) M)) :=
    Gcd.gcd_positive_of_right hMp
  have hcop : Γ ⊢[PRAAx] gcd (gcd (u * a) M) u ≐ one :=
    Gcd.coprime_symm (Gcd.coprime_divisors hu (LeanProofs.IPRA.dvd_refl u) hg1.andE₂)
  have hdvd_a : Γ ⊢[PRAAx] dvd (gcd (u * a) M) a :=
    gauss hpos1 hcop hg1.andE₁
  have hdvd_ua : Γ ⊢[PRAAx] dvd (gcd a M) (u * a) :=
    dvd_congr (mul_comm a u)
      (DiophantineNumberTheory.Coprime.dvd_mul' (Gcd.gcd_positive_of_right hMp) u hg2.andE₁)
  exact dvd_antisymm
    (gcd_greatest_of_dvd hdvd_a hg1.andE₂)
    (gcd_greatest_of_dvd hdvd_ua hg2.andE₂)

private theorem normalize_zero_eq {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat zero) d ≐ natCode zero :=
  wellFormed_eq_of_represents hd (le_refl one)
    (normalize_well_formed (ZT.ofNat zero) d hd)
    (normalize_well_formed (ZT.ofNat zero) one (le_refl one))
    (normalize_preserves_value (ZT.ofNat zero) d hd)
    (natCode_represents zero)
    (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
      ring)

private theorem normalize_congr_num {a b d : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat a) d ≐ normalize (ZT.ofNat b) d :=
  normalize_congr_cross hd hd (by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    rw [natEq h])

private theorem split_at_lt {M k : PTm n} (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] M ≐ k + one + monus M (succ k) :=
  (eq_add_of_le hk).eqTrans (by ipra_ring)

private theorem eqb_mul_zero_right {a F : PTm n} (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] eqb (a * F) zero ≐ eqb a zero := by
  refine .orE (eq_or_ne a zero) ?_ ?_
  · have ha0 : (a ≐ zero) :: Γ ⊢[PRAAx] a ≐ zero := Prf.hyp0
    have h1 : (a ≐ zero) :: Γ ⊢[PRAAx] a * F ≐ zero :=
      (congrMul ha0 (.eqRefl F)).eqTrans (zero_mul F)
    exact (eqb_of_eq h1).eqTrans (eqb_of_eq ha0).eqSymm
  · have hne0 : (neg (a ≐ zero)) :: Γ ⊢[PRAAx] neg (a ≐ zero) := Prf.hyp0
    have hne : (neg (a ≐ zero)) :: Γ ⊢[PRAAx] neg (a * F ≐ zero) := by
      refine .impI ?_
      have h0 : (a * F ≐ zero) :: (neg (a ≐ zero)) :: Γ ⊢[PRAAx] a * F ≐ zero * F :=
        Prf.hyp0.eqTrans (zero_mul F).eqSymm
      exact hne0.wk.impE (mul_right_cancel_one hF.wk.wk h0)
    exact (eqb_of_ne hne).eqTrans (eqb_of_ne hne0).eqSymm

private theorem eqb_mul_right_eq {a b F : PTm n} (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] eqb (a * F) (b * F) ≐ eqb a b := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · have hab : (a ≐ b) :: Γ ⊢[PRAAx] a ≐ b := Prf.hyp0
    exact (eqb_of_eq (congrMul hab (.eqRefl F))).eqTrans (eqb_of_eq hab).eqSymm
  · have hne0 : (neg (a ≐ b)) :: Γ ⊢[PRAAx] neg (a ≐ b) := Prf.hyp0
    have hne : (neg (a ≐ b)) :: Γ ⊢[PRAAx] neg (a * F ≐ b * F) :=
      .impI (hne0.wk.impE (mul_right_cancel_one hF.wk.wk Prf.hyp0))
    exact (eqb_of_ne hne).eqTrans (eqb_of_ne hne0).eqSymm

/-! ## Section A — Subgroup-average algebra and period refinement -/

/-- The trivial subgroup average `H_1 = [0]` equals the zero basis vector. -/
theorem subgroupAverage_one (P : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] subgroupAverage P one P ≐ rationalBasis P zero := by
  refine packed_vectors_eq_of_entries P _ _ ⟨subgroupAverageBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hp] using [subst_subgroupAverage, subst_rationalBasis]
  ipra_scope c sh Δ shifting [P]
  have hrem := (Division.div_mod_of_lt (pos_of_one_le hp) hc).andE₂
  have h1 := subgroupAverage_at P' one P' c hc
  have h2 := normalize_congr_num (le_refl one) (Common.congrEqb hrem (.eqRefl zero))
  exact h1.eqTrans (h2.eqTrans (rational_basis_at P' zero c hc).eqSymm)

/-- Subgroup-average multiplication law: for `P ≐ d * F` and `P ≐ e * G` with `P ≥ 1`,
`H_d * H_e ≐ H_{P / gcd(F, G)}`. -/
theorem subgroupAverage_mul_subgroupAverage {P d F e G : PTm n}
    (hP : Γ ⊢[PRAAx] le one P) (eF : Γ ⊢[PRAAx] P ≐ d * F) (eG : Γ ⊢[PRAAx] P ≐ e * G) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (subgroupAverage P d F) (subgroupAverage P e G) ≐
      subgroupAverage P (quo P (gcd F G)) (gcd F G) := by
  have hPp := pos_of_one_le hP
  have hd1 : Γ ⊢[PRAAx] le one d := Common.one_le_of_pos (pos_of_eq_mul hPp (eF.eqTrans (mul_comm d F)))
  have he1 : Γ ⊢[PRAAx] le one e := Common.one_le_of_pos (pos_of_eq_mul hPp (eG.eqTrans (mul_comm e G)))
  have hF1 : Γ ⊢[PRAAx] le one F := Common.one_le_of_pos (pos_of_eq_mul hPp eF)
  have hG1 : Γ ⊢[PRAAx] le one G := Common.one_le_of_pos (pos_of_eq_mul hPp eG)
  have hFp := pos_of_one_le hF1
  have hg_pos : Γ ⊢[PRAAx] gcd F G ≐ succ (pred (gcd F G)) := gcd_pos (B := G) hFp
  have eg : Γ ⊢[PRAAx] P ≐ gcd F G * quo P (gcd F G) :=
    eq_of_dvd' hg_pos
      (dvd_trans' hg_pos hFp (gcd_dvd_at hg_pos).andE₁ (dvd_of_eq' hFp (eF.eqTrans (mul_comm d F))))
  have hq1 : Γ ⊢[PRAAx] le one (quo P (gcd F G)) := Common.one_le_of_pos (pos_of_eq_mul hPp eg)
  refine packed_vectors_eq_of_entries P _ _ ⟨vectorBody, _, rfl⟩ ⟨subgroupAverageBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hP, hPp, hd1, he1, hF1, hG1, eF, eG, eg, hq1]
    using [subst_rationalProduct, subst_cyclicTensor, subst_subgroupAverage,
      subst_quo, ↓subst_gcd]
  ipra_scope c sh Δ shifting [P, d, F, e, G]
  have hX : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P') ⟶
      represents (entry (Syn.shift (subgroupAverage P' d' F')) (var 0))
        ((ZB.ofNat mulMask).val (var 0) (Syn.shift F')) (Syn.shift d')) := by
    ipra_enter [hu] with [hd1] using [subst_represents, subst_subgroupAverage, ZB.subst_val]
    exact subgroupAverage_represents hd1 hu
  have hY : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P') ⟶
      represents (entry (Syn.shift (subgroupAverage P' e' G')) (var 0))
        ((ZB.ofNat mulMask).val (var 0) (Syn.shift G')) (Syn.shift e')) := by
    ipra_enter [hu] with [he1] using [subst_represents, subst_subgroupAverage, ZB.subst_val]
    exact subgroupAverage_represents he1 hu
  have hC : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P') ⟶
      ZT.eq ((signedDot (ZB.ofNat mulMask) (shiftRevZB (ZB.ofNat mulMask))).val (var 0)
          (Syn.shift (pairT F' (pairT (pairT P' c) G'))))
        ((ZB.ofNat mulMask).val (var 0) (Syn.shift F') *
          (ZB.ofNat mulMask).val (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G'))) := by
    ipra_enter [_hu] using [ZB.subst_val, subst_pairT, ZT.subst_eq, ZT.subst_mul, subst_modSub]
    exact cyclicConv_term (Γ := lt (var 0) (Syn.shift P') :: List.map Fm.shift Δ) (ZB.ofNat mulMask) (ZB.ofNat mulMask)
      (Syn.shift P') (Syn.shift c) (Syn.shift F') (Syn.shift G') (var 0)
  have hrep := cyclic_product_represented (Γ := Δ) (ZB.ofNat mulMask) (ZB.ofNat mulMask)
    (signedDot (ZB.ofNat mulMask) (shiftRevZB (ZB.ofNat mulMask)))
    hd1 he1 hc hX hY hC
  have hconv_eq : ZT.toZ Δ (cyclicConv (ZB.ofNat mulMask) (ZB.ofNat mulMask) P' c F' G') =
      ZT.toZ Δ (ZT.ofNat (shiftedCount P' c F' G')) := by
    have hsum : ZT.toZ Δ (cyclicConv (ZB.ofNat mulMask) (ZB.ofNat mulMask) P' c F' G') =
        ZT.toZ Δ ((ZB.ofNat ShiftedDivisors.shiftedBoth).sum P' (pairT (pairT P' c) (pairT F' G'))) := by
      refine ZB.toZ_sum_congr _ _ _ _ P' ?_
      ipra_enter [_hu] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
      let Δᵤ := lt (var 0) (Syn.shift P') :: List.map Fm.shift Δ
      have ht := cyclicConv_term (Γ := Δᵤ) (ZB.ofNat mulMask) (ZB.ofNat mulMask)
        (Syn.shift P') (Syn.shift c) (Syn.shift F') (Syn.shift G') (var 0)
      have hb := ShiftedDivisors.shiftedBoth_at (Γ := Δᵤ)
        (Syn.shift P') (Syn.shift c) (Syn.shift F') (Syn.shift G') (var 0)
      apply ZT.derive
      have e1 := ZT.toZ_eq ht
      have e2 : ZT.toZ Δᵤ ((ZB.ofNat ShiftedDivisors.shiftedBoth).val (var 0)
            (pairT (pairT (Syn.shift P') (Syn.shift c)) (pairT (Syn.shift F') (Syn.shift G')))) =
          Groth.ι (Q.mk Δᵤ (eqb (rem (var 0) (Syn.shift F')) zero)) *
            Groth.ι (Q.mk Δᵤ (eqb (rem (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G')) zero)) := by
        have hnb := natEq hb
        have hz : Syn.subst ![var 0, pairT (pairT (Syn.shift P') (Syn.shift c)) (pairT (Syn.shift F') (Syn.shift G'))] (zero : PTm 2) = zero := PTm.subst_zero _
        show Groth.ι (Q.mk Δᵤ (inst2 ShiftedDivisors.shiftedBoth (var 0) _)) -
            Groth.ι (Q.mk Δᵤ (Syn.subst ![var 0, _] (zero : PTm 2))) = _
        rw [hz, Q.mk_zero, map_zero, sub_zero]
        simpa only [Q.mk_mul, map_mul] using hnb
      have hL : ZT.toZ Δᵤ ((ZB.ofNat mulMask).val (var 0) (Syn.shift F')) =
          Groth.ι (Q.mk Δᵤ (eqb (rem (var 0) (Syn.shift F')) zero)) := by
        show Groth.ι (Q.mk Δᵤ (inst2 mulMask (var 0) (Syn.shift F'))) -
            Groth.ι (Q.mk Δᵤ (Syn.subst ![var 0, Syn.shift F'] (zero : PTm 2))) = _
        rw [mulMask_at, show Syn.subst ![var 0, Syn.shift F'] (zero : PTm 2) = zero from PTm.subst_zero _,
          Q.mk_zero, map_zero, sub_zero]
      have hR : ZT.toZ Δᵤ ((ZB.ofNat mulMask).val (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G')) =
          Groth.ι (Q.mk Δᵤ (eqb (rem (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G')) zero)) := by
        show Groth.ι (Q.mk Δᵤ (inst2 mulMask (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G'))) -
            Groth.ι (Q.mk Δᵤ (Syn.subst ![modSub (Syn.shift P') (Syn.shift c) (var 0), Syn.shift G'] (zero : PTm 2))) = _
        rw [mulMask_at, show Syn.subst ![modSub (Syn.shift P') (Syn.shift c) (var 0), Syn.shift G'] (zero : PTm 2) = zero from PTm.subst_zero _,
          Q.mk_zero, map_zero, sub_zero]
      calc ZT.toZ Δᵤ ((signedDot (ZB.ofNat mulMask) (shiftRevZB (ZB.ofNat mulMask))).val (var 0)
              (pairT (Syn.shift F') (pairT (pairT (Syn.shift P') (Syn.shift c)) (Syn.shift G'))))
          = ZT.toZ Δᵤ ((ZB.ofNat mulMask).val (var 0) (Syn.shift F') *
              (ZB.ofNat mulMask).val (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G')) := e1
        _ = ZT.toZ Δᵤ ((ZB.ofNat mulMask).val (var 0) (Syn.shift F')) *
              ZT.toZ Δᵤ ((ZB.ofNat mulMask).val (modSub (Syn.shift P') (Syn.shift c) (var 0)) (Syn.shift G')) := by
            rw [ZT.toZ_mul]
        _ = ZT.toZ Δᵤ ((ZB.ofNat ShiftedDivisors.shiftedBoth).val (var 0)
              (pairT (pairT (Syn.shift P') (Syn.shift c)) (pairT (Syn.shift F') (Syn.shift G')))) := by
            rw [hL, hR, e2]
    rw [hsum]
    have hneg0 : Δ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) P' (pairT (pairT P' c) (pairT F' G')) ≐ zero :=
      sum_zero_of_all (zero : PTm 2) (pairT (pairT P' c) (pairT F' G')) (.allI (by simpa [inst2] using (Prf.eqRefl zero))) P'
    simp only [ZB.sum, ZB.ofNat, ZT.toZ_mk, ZT.toZ_ofNat, shiftedCount]
    rw [natEq hneg0]
    simp only [Q.mk_zero, map_zero, sub_zero]
  have hdual := shifted_duality (c := c) hPp eF eG
  have hnorm : Δ ⊢[PRAAx]
      normalize (cyclicConv (ZB.ofNat mulMask) (ZB.ofNat mulMask) P' c F' G') (d' * e') ≐
      normalize (ZT.ofNat (eqb (rem c (gcd F' G')) zero)) (quo P' (gcd F' G')) := by
    refine normalize_congr_cross (positive_product hd1 he1) hq1 ?_
    apply ZT.derive
    have hPFG_pos : Δ ⊢[PRAAx] P' * F' * G' ≐ succ (pred (P' * F' * G')) :=
      pos_of_one_le (positive_product (positive_product hP hF1) hG1)
    have hcross_nat : Δ ⊢[PRAAx]
        (P' * F' * G') * (shiftedCount P' c F' G' * quo P' (gcd F' G')) ≐
        (P' * F' * G') * (eqb (rem c (gcd F' G')) zero * (d' * e')) := by
      have hL : Δ ⊢[PRAAx]
          (P' * F' * G') * (shiftedCount P' c F' G' * quo P' (gcd F' G')) ≐
          P' * quo P' (gcd F' G') * (F' * G' * shiftedCount P' c F' G') := by ipra_ring
      have hL2 := congrMul (.eqRefl (P' * quo P' (gcd F' G'))) hdual
      have hL3 : Δ ⊢[PRAAx]
          P' * quo P' (gcd F' G') * (P' * (gcd F' G' * eqb (rem c (gcd F' G')) zero)) ≐
          P' * P' * (gcd F' G' * quo P' (gcd F' G')) * eqb (rem c (gcd F' G')) zero := by
        ipra_ring
      have hL4 := congrMul (congrMul (congrMul eF eG) eg.eqSymm)
        (.eqRefl (eqb (rem c (gcd F' G')) zero))
      have hR : Δ ⊢[PRAAx]
          d' * F' * (e' * G') * P' * eqb (rem c (gcd F' G')) zero ≐
          (P' * F' * G') * (eqb (rem c (gcd F' G')) zero * (d' * e')) := by ipra_ring
      exact hL.eqTrans (hL2.eqTrans (hL3.eqTrans (hL4.eqTrans hR)))
    have hnat_eq := Combinatorics.BinomialIdentities.mul_cancel hPFG_pos hcross_nat
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    rw [hconv_eq]
    simp only [ZT.toZ_ofNat]
    simpa only [Q.mk_mul, map_mul] using natEq hnat_eq
  exact hrep.eqTrans (hnorm.eqTrans (subgroupAverage_at P' (quo P' (gcd F' G')) (gcd F' G') c hc).eqSymm)

/-- Period-refinement embedding maps `subgroupAverage M d F` directly to
`subgroupAverage (M * K) d (F * K)`. -/
theorem embedVector_subgroupAverage (M K d F : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M K (subgroupAverage M d F) ≐
      subgroupAverage (M * K) d (F * K) := by
  refine packed_vectors_eq_of_entries (M * K) _ _ ⟨embedBody, _, rfl⟩ ⟨subgroupAverageBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hK, hd, hF]
    using [subst_embedVector, subst_subgroupAverage]
  ipra_scope c sh Δ shifting [M, K, d, F]
  ipra_cases (eq_or_ne (rem c K') zero) as [hdiv, hndiv] with [hK, hd, hF, hc]
  · have hc_eq : (rem c K' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c K' * K' :=
      (dvd_of_rem_eq_zero hK hdiv).eqTrans (mul_comm _ _)
    have hq_lt : (rem c K' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c K') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hrem_eq : (rem c K' ≐ zero) :: Δ ⊢[PRAAx] rem c (F' * K') ≐ rem (quo c K') F' * K' :=
      (congrAp2 remF hc_eq (.eqRefl (F' * K'))).eqTrans (rem_mul_scale (quo c K') hF hK)
    have heqb : (rem c K' ≐ zero) :: Δ ⊢[PRAAx]
        eqb (rem (quo c K') F') zero ≐ eqb (rem c (F' * K')) zero :=
      ((eqb_mul_zero_right hK).eqSymm).eqTrans
        (Common.congrEqb hrem_eq.eqSymm (.eqRefl zero))
    have hL := (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' K' (subgroupAverage M' d' F') (quo c K') hK hq_lt).eqTrans
        (recode_eq_of_rationalEq (rationalEq_of_eq (subgroupAverage_at M' d' F' (quo c K') hq_lt))))
    have hR := subgroupAverage_at (M' * K') d' (F' * K') c hc
    have hmid := normalize_congr_num hd heqb
    exact hL.eqTrans ((normalize_fixed_point (Γ := (rem c K' ≐ zero) :: Δ) _
      (normalize_well_formed _ _ hd)).eqTrans (hmid.eqTrans hR.eqSymm))
  · have hndFK : (neg (rem c K' ≐ zero)) :: Δ ⊢[PRAAx] neg (rem c (F' * K') ≐ zero) := by
      refine .impI ?_
      have hKp : (rem c (F' * K') ≐ zero) :: (neg (rem c K' ≐ zero)) :: Δ ⊢[PRAAx]
          K' ≐ succ (pred K') := pos_of_one_le hK.wk
      have hFKp : (rem c (F' * K') ≐ zero) :: (neg (rem c K' ≐ zero)) :: Δ ⊢[PRAAx]
          F' * K' ≐ succ (pred (F' * K')) := pos_of_one_le (positive_product hF.wk hK.wk)
      have hdvdK := dvd_trans' hKp hFKp
        (dvd_of_eq' hKp (w := F') (mul_comm F' K')) Prf.hyp0
      exact hndiv.wk.impE hdvdK
    have hmid := normalize_congr_num hd (eqb_of_ne hndFK)
    have hL := embedVector_at_nonmul M' K' (subgroupAverage M' d' F') c hc hndiv
    have hR := (subgroupAverage_at (M' * K') d' (F' * K') c hc).eqTrans
      (hmid.eqTrans (normalize_zero_eq hd))
    exact hL.eqTrans hR.eqSymm

/-- Left annihilation of an embedded nontrivial subgroup average by `E_{M*K}`. -/
theorem rationalProjector_annihilate_embedded_subgroup_left {M K d F : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (eM : Γ ⊢[PRAAx] M ≐ d * F) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (embedVector M K (subgroupAverage M d F)) (rationalProjector (M * K)) ≐
      rationalZero (M * K) := by
  have hd1 := le_trans Common.one_le_two hd
  have hF1 : Γ ⊢[PRAAx] le one F := Common.one_le_of_pos (pos_of_eq_mul (pos_of_one_le hM) eM)
  have he := embedVector_subgroupAverage M K d F hK hd1 hF1
  have eMK : Γ ⊢[PRAAx] M * K ≐ d * (F * K) :=
    (congrMul eM (.eqRefl K)).eqTrans (mul_assoc d F K)
  have hcongr : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (embedVector M K (subgroupAverage M d F)) (rationalProjector (M * K)) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (subgroupAverage (M * K) d (F * K)) (rationalProjector (M * K)) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), he, .eqRefl (rationalProjector (M * K))]
      using [subst_rationalProduct, subst_cyclicTensor]
  exact hcongr.eqTrans (rationalProjector_annihilate_subgroup_left (positive_product hM hK) eMK hd)

/-- Right annihilation of an embedded nontrivial subgroup average by `E_{M*K}`. -/
theorem rationalProjector_annihilate_embedded_subgroup_right {M K d F : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (eM : Γ ⊢[PRAAx] M ≐ d * F) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (subgroupAverage M d F)) ≐
      rationalZero (M * K) :=
  (cyclic_product_comm (M * K) (rationalProjector (M * K))
      (embedVector M K (subgroupAverage M d F))).eqTrans
    (rationalProjector_annihilate_embedded_subgroup_left hM hK eM hd)

/-! ## Section B — Exact cyclic hit count, cyclic averages, and cyclic orthogonality modulo `E_{M*K}` -/

private def cyclicHitBody : PTm 2 :=
  eqb (rem (var 0 * fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

/-- Number of exponents `e < M` satisfying `e · a ≡ c (mod M)`. -/
def cyclicHitCount (M a c : PTm n) : PTm n :=
  ap2 (sumF cyclicHitBody) M (pairT a (pairT M c))

ipra_subst cyclicHitCount [subst_sumF_app, subst_pairT]

private theorem cyclicHitBody_at (e a M c : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicHitBody e (pairT a (pairT M c)) ≐ eqb (rem (e * a) M) c := by
  ipra_eval [cyclicHitBody, subst_rem, subst_eqb]

private def cyclicSumBody : PTm 2 :=
  natCode (cyclicHitCount (fstT (var 1)) (sndT (var 1)) (var 0))

private def cyclicAvgBody : PTm 2 :=
  normalize (ZT.ofNat (cyclicHitCount (fstT (var 1)) (sndT (var 1)) (var 0))) (fstT (var 1))

/-- Unnormalized cyclic sum `∑_{e < M} [e · a mod M]`. -/
def cyclicSum (M a : PTm n) : PTm n :=
  sequence cyclicSumBody M (pairT M a)

ipra_subst cyclicSum [subst_sequence, subst_pairT]

/-- Normalized cyclic average `(1 / M) ∑_{e < M} [e · a mod M]`. -/
def cyclicAvg (M a : PTm n) : PTm n :=
  sequence cyclicAvgBody M (pairT M a)

ipra_subst cyclicAvg [subst_sequence, subst_pairT]

theorem cyclicSum_at (M a c : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (cyclicSum M a) c ≐ natCode (cyclicHitCount M a c) := by
  refine (sequence_decode cyclicSumBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT M a] cyclicSumBody ≐ _
  simp only [cyclicSumBody, subst_natCode, subst_cyclicHitCount, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact natCode_congr (by
    ipra_congr (cyclicHitCount (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair M a, snd_pair M a, .eqRefl c] using [subst_cyclicHitCount])

theorem cyclicAvg_at (M a c : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (cyclicAvg M a) c ≐ normalize (ZT.ofNat (cyclicHitCount M a c)) M := by
  refine (sequence_decode cyclicAvgBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT M a] cyclicAvgBody ≐ _
  simp only [cyclicAvgBody, subst_normalize, ZT.subst_ofNat, subst_cyclicHitCount,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (normalize (ZT.ofNat (cyclicHitCount (var 0) (var 1) (var 2))) (var 0) : PTm 3)
    with [fst_pair M a, snd_pair M a, .eqRefl c]
    using [subst_normalize, ZT.subst_ofNat, subst_cyclicHitCount]

private def remEqBody : PTm 2 :=
  eqb (rem (var 0) (fstT (var 1))) (sndT (var 1))

private theorem remEqBody_at (e d r : PTm n) :
    Γ ⊢[PRAAx] inst2 remEqBody e (pairT d r) ≐ eqb (rem e d) r := by
  ipra_eval [remEqBody, subst_rem, subst_eqb]

private theorem sum_remEq_block (k d r : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] lt r d) :
    Γ ⊢[PRAAx] ap2 (sumF remEqBody) (k * d) (pairT d r) ≐ k := by
  have hdp := pos_of_one_le hd
  ipra_induct k using [subst_sumF_app, subst_pairT]
  · exact (congrAp2 (sumF remEqBody) (zero_mul d) (.eqRefl _)).eqTrans (sum_zero _ _)
  · ipra_step [ih] with [hd, hdp, hr] using [subst_sumF_app, subst_pairT]
    ipra_scope k sh Δ shifting [d, r]
    have hmul_eq : Δ ⊢[PRAAx] succ k * d' ≐ k * d' + d' := by ipra_ring
    have hsp := (congrAp2 (sumF remEqBody) hmul_eq (.eqRefl _)).eqTrans
      (sum_split remEqBody (k * d') d' (pairT d' r'))
    have htail_val : Δ ⊢[PRAAx] ap2 (sumF (offB remEqBody)) d' (pairT (k * d') (pairT d' r')) ≐ one := by
      have hd_split : Δ ⊢[PRAAx] d' ≐ r' + one + monus d' (succ r') := split_at_lt hr
      have hsp3 := (congrAp2 (sumF (offB remEqBody)) hd_split (.eqRefl _)).eqTrans
        (sum_split₃ (offB remEqBody) r' one (monus d' (succ r')) (pairT (k * d') (pairT d' r')))
      have hseg1 : Δ ⊢[PRAAx]
          ap2 (sumF (offB remEqBody)) r' (pairT (k * d') (pairT d' r')) ≐ zero := by
        refine sum_zero_of_bounded (offB remEqBody) (pairT (k * d') (pairT d' r')) r' ?_
        ipra_enter [hj] with [hdp, hr] using [subst_inst2, subst_pairT]
        ipra_scope j sh₁ Δ₁ shifting [k, d', r']
        have hj_lt : Δ₁ ⊢[PRAAx] lt j d'' := le_trans hj (le_of_lt hr)
        have hrem_j : Δ₁ ⊢[PRAAx] rem (k' * d'' + j) d'' ≐ j :=
          (congrAp2 remF (congrAdd (mul_comm k' d'') (.eqRefl j)) (.eqRefl d'')).eqTrans
            ((DiophantineNumberTheory.ModularCertificate.rem_add_mul hdp k' j).eqTrans
              (Division.div_mod_of_lt hdp hj_lt).andE₂)
        have hne : Δ₁ ⊢[PRAAx] neg (rem (k' * d'' + j) d'' ≐ r'') :=
          .impI (lt_irrefl r'' .bot
            (le_congr (congrSucc (hrem_j.wk.eqSymm.eqTrans Prf.hyp0)) (.eqRefl r'') hj.wk))
        have hoff : Δ₁ ⊢[PRAAx] inst2 (offB remEqBody) j (pairT (k' * d'') (pairT d'' r'')) ≐
            inst2 remEqBody (k' * d'' + j) (pairT d'' r'') := by
          simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
            PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact congrInst2 remEqBody (congrAdd (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)
        exact hoff.eqTrans ((remEqBody_at (k' * d'' + j) d'' r'').eqTrans (eqb_of_ne hne))
      have hseg2 : Δ ⊢[PRAAx]
          ap2 (sumF (offB (offB remEqBody))) one (pairT r' (pairT (k * d') (pairT d' r'))) ≐ one := by
        have h1 := sum_singleton (Γ := Δ) (offB (offB remEqBody)) (pairT r' (pairT (k * d') (pairT d' r')))
        have hoff : Δ ⊢[PRAAx]
            inst2 (offB (offB remEqBody)) zero (pairT r' (pairT (k * d') (pairT d' r'))) ≐
            eqb (rem (k * d' + (r' + zero)) d') r' := by
          ipra_eval [offB, remEqBody, subst_rem, subst_eqb]
        have hrem_r : Δ ⊢[PRAAx] rem (k * d' + (r' + zero)) d' ≐ r' :=
          (congrAp2 remF (congrAdd (mul_comm k d') (add_zero r')) (.eqRefl d')).eqTrans
            ((DiophantineNumberTheory.ModularCertificate.rem_add_mul hdp k r').eqTrans
              (Division.div_mod_of_lt hdp hr).andE₂)
        exact h1.eqTrans (hoff.eqTrans (eqb_of_eq hrem_r))
      have hseg3 : Δ ⊢[PRAAx]
          ap2 (sumF (offB (offB remEqBody))) (monus d' (succ r'))
            (pairT (r' + one) (pairT (k * d') (pairT d' r'))) ≐ zero := by
        refine sum_zero_of_bounded (offB (offB remEqBody))
          (pairT (r' + one) (pairT (k * d') (pairT d' r'))) (monus d' (succ r')) ?_
        ipra_enter [hj] with [hdp, hr] using [subst_inst2, subst_pairT]
        ipra_scope j sh₁ Δ₁ shifting [k, d', r']
        have hl : Δ₁ ⊢[PRAAx] succ (r'' + one + j) ≐ succ r'' + succ j := by ipra_ring
        have hlt_d : Δ₁ ⊢[PRAAx] lt (r'' + one + j) d'' :=
          le_congr hl.eqSymm (eq_add_of_le hr).eqSymm (add_le_add_left (succ r'') hj)
        have hrem_j : Δ₁ ⊢[PRAAx] rem (k' * d'' + (r'' + one + j)) d'' ≐ r'' + one + j :=
          (congrAp2 remF (congrAdd (mul_comm k' d'') (.eqRefl _)) (.eqRefl d'')).eqTrans
            ((DiophantineNumberTheory.ModularCertificate.rem_add_mul hdp k' _).eqTrans
              (Division.div_mod_of_lt hdp hlt_d).andE₂)
        have hgt : Δ₁ ⊢[PRAAx] lt r'' (r'' + one + j) := le_of_eq_add (d := j) (by ipra_ring)
        have hne : Δ₁ ⊢[PRAAx] neg (rem (k' * d'' + (r'' + one + j)) d'' ≐ r'') :=
          .impI (lt_irrefl r'' .bot
            (le_congr (.eqRefl (succ r'')) (hrem_j.wk.eqSymm.eqTrans Prf.hyp0) hgt.wk))
        have hoff : Δ₁ ⊢[PRAAx]
            inst2 (offB (offB remEqBody)) j (pairT (r'' + one) (pairT (k' * d'') (pairT d'' r''))) ≐
            eqb (rem (k' * d'' + (r'' + one + j)) d'') r'' := by
          ipra_eval [offB, remEqBody, subst_rem, subst_eqb]
        exact hoff.eqTrans (eqb_of_ne hne)
      exact hsp3.eqTrans ((congrAdd (congrAdd hseg1 hseg2) hseg3).eqTrans
        ((congrAdd (zero_add one) (.eqRefl zero)).eqTrans (add_zero one)))
    exact hsp.eqTrans ((congrAdd ih htail_val).eqTrans ((add_succ k zero).eqTrans (congrSucc (add_zero k))))

private theorem mod_mul_coprime_inj_le {a' d x y c' : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hcop : Γ ⊢[PRAAx] gcd a' d ≐ one)
    (hxy : Γ ⊢[PRAAx] le x y) (hylt : Γ ⊢[PRAAx] lt y d)
    (hx : Γ ⊢[PRAAx] rem (x * a') d ≐ c') (hy : Γ ⊢[PRAAx] rem (y * a') d ≐ c') :
    Γ ⊢[PRAAx] x ≐ y := by
  have hdp := pos_of_one_le hd
  have hcop_sym := gcd_comm_one hdp hcop
  have hdiff : Γ ⊢[PRAAx] x + monus y x ≐ y := (eq_add_of_le hxy).eqSymm
  have hmul : Γ ⊢[PRAAx] rem (x * a' + monus y x * a') d ≐ rem (x * a' + zero) d :=
    (congrAp2 remF ((add_mul x (monus y x) a').eqSymm.eqTrans (congrMul hdiff (.eqRefl a'))) (.eqRefl d)).eqTrans
      (hy.eqTrans (hx.eqSymm.eqTrans (congrAp2 remF (add_zero _).eqSymm (.eqRefl d))))
  have hdvd_prod : Γ ⊢[PRAAx] dvd d (a' * monus y x) :=
    (congrAp2 remF (mul_comm a' (monus y x)) (.eqRefl d)).eqTrans
      ((rem_cancel_left hdp hmul).eqTrans (rem_zero d))
  have hdvd_d : Γ ⊢[PRAAx] dvd d (monus y x) := gauss hdp hcop_sym hdvd_prod
  have hlt_add : Γ ⊢[PRAAx] le (succ (monus y x)) (x + succ (monus y x)) :=
    le_of_eq_add (d := x) (add_comm x (succ (monus y x)))
  have hsucc_eq : Γ ⊢[PRAAx] x + succ (monus y x) ≐ succ y :=
    (add_succ x (monus y x)).eqTrans (congrSucc hdiff)
  have hlt_d : Γ ⊢[PRAAx] lt (monus y x) d :=
    le_trans (le_congr (.eqRefl (succ (monus y x))) hsucc_eq hlt_add) hylt
  have hm0 : Γ ⊢[PRAAx] monus y x ≐ zero := by
    have heq := dvd_of_rem_eq_zero hd hdvd_d
    refine .orE (zero_or_succ (quo (monus y x) d)) ?_ ?_
    · exact heq.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (mul_zero d))
    · have hge : (quo (monus y x) d ≐ succ (pred (quo (monus y x) d))) :: Γ ⊢[PRAAx]
          le d (monus y x) :=
        le_of_eq_add (d := d * pred (quo (monus y x) d))
          (heq.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans
            ((mul_succ d _).eqTrans (add_comm _ _))))
      exact .botE _ (lt_irrefl (monus y x) .bot (le_trans hlt_d.wk hge))
  exact (add_zero x).eqSymm.eqTrans ((congrAdd (.eqRefl x) hm0.eqSymm).eqTrans hdiff)

private theorem mod_mul_coprime_inj {a' d r₁ r₂ c' : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hcop : Γ ⊢[PRAAx] gcd a' d ≐ one)
    (hr₁ : Γ ⊢[PRAAx] lt r₁ d) (hr₂ : Γ ⊢[PRAAx] lt r₂ d)
    (h1 : Γ ⊢[PRAAx] rem (r₁ * a') d ≐ c') (h2 : Γ ⊢[PRAAx] rem (r₂ * a') d ≐ c') :
    Γ ⊢[PRAAx] r₁ ≐ r₂ :=
  .orE (le_total r₁ r₂)
    (mod_mul_coprime_inj_le hd.wk hcop.wk Prf.hyp0 hr₂.wk h1.wk h2.wk)
    ((mod_mul_coprime_inj_le hd.wk hcop.wk Prf.hyp0 hr₁.wk h2.wk h1.wk).eqSymm)

/-- Exact cyclic hit count: `#{e < M | e · a ≡ c (mod M)} ≐ amount (gcd a M) c`. -/
theorem cyclicHitCount_eq {M a c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] cyclicHitCount M a c ≐ amount (gcd a M) c := by
  have hMp := pos_of_one_le hM
  let g := gcd a M
  let a' := quo a g
  let d := quo M g
  have hg_pos : Γ ⊢[PRAAx] g ≐ succ (pred g) := Gcd.gcd_positive_of_right hMp
  have hg1 : Γ ⊢[PRAAx] le one g := Common.one_le_of_pos hg_pos
  have hg_dvd := gcd_dvd_at hg_pos
  have ea : Γ ⊢[PRAAx] a ≐ g * a' := eq_of_dvd' hg_pos hg_dvd.andE₁
  have eM : Γ ⊢[PRAAx] M ≐ g * d := eq_of_dvd' hg_pos hg_dvd.andE₂
  have hd_pos : Γ ⊢[PRAAx] d ≐ succ (pred d) := pos_of_eq_mul hMp eM
  have hd1 : Γ ⊢[PRAAx] le one d := Common.one_le_of_pos hd_pos
  ipra_cases (eq_or_ne (rem c g) zero) as [hcg, hncg] with [hM, hMp, hc, hg_pos, hg1, ea, eM, hd_pos, hd1]
  · let Δ := (rem c g ≐ zero) :: Γ
    let c' := quo c g
    have hc_eq : Δ ⊢[PRAAx] c ≐ g * c' := dvd_of_rem_eq_zero hg1 hcg
    have hc'_lt : Δ ⊢[PRAAx] lt c' d :=
      lt_of_mul_lt_mul_right (lt_congr (hc_eq.eqTrans (mul_comm g c')) (eM.eqTrans (mul_comm g d)) hc)
    have hRHS : Δ ⊢[PRAAx] amount g c ≐ g := by
      unfold amount
      exact (congrMul (.eqRefl g) (eqb_of_eq hcg)).eqTrans (Common.mul_one_right g)
    refine .orE (zero_or_succ a') ?_ ?_
    · let Δ₀ := (a' ≐ zero) :: Δ
      have ha0 : Δ₀ ⊢[PRAAx] a ≐ zero :=
        ea.wk.eqTrans ((congrMul (.eqRefl g) Prf.hyp0).eqTrans (mul_zero g))
      have hgM : Δ₀ ⊢[PRAAx] g ≐ M :=
        (Gcd.congrGcd ha0 (.eqRefl M)).eqTrans (Gcd.gcd_zero_left M)
      have hc0 : Δ₀ ⊢[PRAAx] c ≐ zero := by
        have hd1' : Δ₀ ⊢[PRAAx] d ≐ one :=
          mul_right_cancel_one hg1.wk
            ((mul_comm d g).eqTrans (eM.wk.eqSymm.eqTrans (hgM.eqSymm.eqTrans (one_mul g).eqSymm)))
        have hc'0 : Δ₀ ⊢[PRAAx] c' ≐ zero :=
          le_antisymm (Common.le_of_lt_succ (lt_congr (.eqRefl c') hd1' hc'_lt.wk)) (zero_le c')
        exact hc_eq.wk.eqTrans ((congrMul (.eqRefl g) hc'0).eqTrans (mul_zero g))
      have hall : Δ₀ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
          inst2 cyclicHitBody (var 0) (Syn.shift (pairT a (pairT M c))) ≐ Syn.shift one) := by
        ipra_enter [_he] with [ha0, hc0] using [subst_inst2, subst_pairT]
        exact (cyclicHitBody_at (var 0) _ _ _).eqTrans
          (eqb_of_eq ((congrAp2 remF ((congrMul (.eqRefl _) ha0).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans
            ((rem_zero _).eqTrans hc0.eqSymm)))
      have hsum := SumTactics.sum_const_of cyclicHitBody M one (pairT a (pairT M c)) hall
      exact hsum.eqTrans ((Common.mul_one_right M).eqTrans (hgM.eqSymm.eqTrans hRHS.wk.eqSymm))
    · let Δ₁ := (a' ≐ succ (pred a')) :: Δ
      have ha'_pos : Δ₁ ⊢[PRAAx] a' ≐ succ (pred a') := Prf.hyp0
      have ha_pos : Δ₁ ⊢[PRAAx] a ≐ succ (pred a) :=
        pos_of_one_le (le_congr (.eqRefl one) ea.wk.eqSymm
          (positive_product hg1.wk (Common.one_le_of_pos ha'_pos)))
      have hcop : Δ₁ ⊢[PRAAx] gcd a' d ≐ one := coprime_quotients ha_pos
      have hdvd1 : Δ₁ ⊢[PRAAx] dvd (gcd a' d) c' :=
        dvd_congr_left hcop.eqSymm (Division.rem_by_one c')
      have hsol_disj := congruence_solvable ha'_pos hd_pos.wk hdvd1
      have hrem_c' : Δ₁ ⊢[PRAAx] rem c' d ≐ c' := (Division.div_mod_of_lt hd_pos.wk hc'_lt.wk).andE₂
      have solve_branch : ∀ r₀ : PTm n,
          (rem (a' * r₀) d ≐ rem c' d) :: Δ₁ ⊢[PRAAx]
            cyclicHitCount M a c ≐ amount g c := by
        intro r₀
        let Δb := (rem (a' * r₀) d ≐ rem c' d) :: Δ₁
        let r₁ := rem r₀ d
        have hr₁_lt : Δb ⊢[PRAAx] lt r₁ d :=
          (div_mod_at (x := r₀) hd_pos.wk.wk).andE₂
        have hr₁_sol : Δb ⊢[PRAAx] rem (r₁ * a') d ≐ c' := by
          have h1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δb) hd_pos.wk.wk
            (x := rem r₀ d) (y := r₀) (x' := a') (y' := a')
            (rem_idem hd_pos.wk.wk) (.eqRefl (rem a' d))
          exact h1.eqTrans ((congrAp2 remF (mul_comm r₀ a') (.eqRefl d)).eqTrans
            (Prf.hyp0.eqTrans hrem_c'.wk))
        have hd1_b : Δb ⊢[PRAAx] le one d := hd1.wk.wk
        have hd_pos_b : Δb ⊢[PRAAx] d ≐ succ (pred d) := hd_pos.wk.wk
        have hg1_b : Δb ⊢[PRAAx] le one g := hg1.wk.wk
        have ea_b : Δb ⊢[PRAAx] a ≐ g * a' := ea.wk.wk
        have eM_b : Δb ⊢[PRAAx] M ≐ g * d := eM.wk.wk
        have hc_eq_b : Δb ⊢[PRAAx] c ≐ g * c' := hc_eq.wk.wk
        have hcop_b : Δb ⊢[PRAAx] gcd a' d ≐ one := hcop.wk
        have hcongr : Δb ⊢[PRAAx]
            ap2 (sumF cyclicHitBody) M (pairT a (pairT M c)) ≐
            ap2 (sumF remEqBody) M (pairT d r₁) := by
          refine sum_congr_bounded cyclicHitBody remEqBody (pairT a (pairT M c)) (pairT d r₁) M ?_
          ipra_enter [_he] with [hd1_b, hd_pos_b, hg1_b, ea_b, eM_b, hc_eq_b, hcop_b, hr₁_lt, hr₁_sol]
            using [subst_inst2, subst_pairT, subst_rem, subst_quo, ↓subst_gcd]
          let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
          let e : PTm (n + 1) := var 0
          let Δₑ := lt e (S M) :: List.map Fm.shift Δb
          have hre_lt : Δₑ ⊢[PRAAx] lt (rem e (S d)) (S d) := (div_mod_at (x := e) hd_pos_b).andE₂
          have hrem_e : Δₑ ⊢[PRAAx] rem (e * S a) (S M) ≐ S g * rem (rem e (S d) * S a') (S d) := by
            have hre : Δₑ ⊢[PRAAx] e * (S g * S a') ≐ S g * (e * S a') := by ipra_ring
            have h1 := congrAp2 remF ((congrMul (.eqRefl e) ea_b).eqTrans hre) eM_b
            have h2 := Division.rem_scale (Γ := Δₑ) (S g) (e * S a') (S d)
            have h3 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δₑ) hd_pos_b
              (x := e) (y := rem e (S d)) (x' := S a') (y' := S a')
              (rem_idem hd_pos_b).eqSymm (.eqRefl (rem (S a') (S d)))
            exact h1.eqTrans (h2.eqTrans (congrMul (.eqRefl (S g)) h3))
          have h1 := Common.congrEqb hrem_e hc_eq_b
          have h2 : Δₑ ⊢[PRAAx]
              eqb (S g * rem (rem e (S d) * S a') (S d)) (S g * S c') ≐
              eqb (rem (rem e (S d) * S a') (S d)) (S c') :=
            (Common.congrEqb (mul_comm (S g) _) (mul_comm (S g) _)).eqTrans (eqb_mul_right_eq hg1_b)
          have heq_rhs : Δₑ ⊢[PRAAx]
              eqb (rem (rem e (S d) * S a') (S d)) (S c') ≐ eqb (rem e (S d)) (S r₁) := by
            refine .orE (eq_or_ne (rem e (S d)) (S r₁)) ?_ ?_
            · have heq : (rem e (S d) ≐ S r₁) :: Δₑ ⊢[PRAAx] rem e (S d) ≐ S r₁ := Prf.hyp0
              have hhit := (congrAp2 remF (congrMul heq (.eqRefl (S a'))) (.eqRefl (S d))).eqTrans hr₁_sol.wk
              exact (eqb_of_eq hhit).eqTrans (eqb_of_eq heq).eqSymm
            · have hne0 : (neg (rem e (S d) ≐ S r₁)) :: Δₑ ⊢[PRAAx] neg (rem e (S d) ≐ S r₁) := Prf.hyp0
              have hmiss : (neg (rem e (S d) ≐ S r₁)) :: Δₑ ⊢[PRAAx]
                  neg (rem (rem e (S d) * S a') (S d) ≐ S c') :=
                .impI (hne0.wk.impE (mod_mul_coprime_inj hd1_b.wk.wk hcop_b.wk.wk
                  hre_lt.wk.wk hr₁_lt.wk.wk Prf.hyp0 hr₁_sol.wk.wk))
              exact (eqb_of_ne hmiss).eqTrans (eqb_of_ne hne0).eqSymm
          exact (cyclicHitBody_at e (S a) (S M) (S c)).eqTrans
            (h1.eqTrans (h2.eqTrans (heq_rhs.eqTrans (remEqBody_at e (S d) (S r₁)).eqSymm)))
        have hsum_gd := (congrAp2 (sumF remEqBody) eM.wk.wk (.eqRefl (pairT d r₁))).eqTrans
          (sum_remEq_block g d r₁ hd1.wk.wk hr₁_lt)
        exact hcongr.eqTrans (hsum_gd.eqTrans hRHS.wk.wk.eqSymm)
      refine .orE hsol_disj ?_ ?_
      · exact solve_branch (Bezout.cur one zero (succ d) a' d * quo c' (gcd a' d))
      · exact solve_branch (pred d * (Bezout.cur one zero (succ d) a' d * quo c' (gcd a' d)))
  · let Δ := (neg (rem c g ≐ zero)) :: Γ
    have hRHS : Δ ⊢[PRAAx] amount g c ≐ zero := by
      unfold amount
      exact (congrMul (.eqRefl g) (eqb_of_ne hncg)).eqTrans (mul_zero g)
    have hzero : Δ ⊢[PRAAx] cyclicHitCount M a c ≐ zero := by
      refine sum_zero_of_bounded cyclicHitBody (pairT a (pairT M c)) M ?_
      ipra_enter [_he] with [hg1, hg_pos, ea, eM, hncg, hMp]
        using [subst_inst2, subst_pairT, subst_rem]
      let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
      let e : PTm (n + 1) := var 0
      let Δₑ := lt e (S M) :: List.map Fm.shift Δ
      have hre : Δₑ ⊢[PRAAx] e * (S g * S a') ≐ S g * (e * S a') := by ipra_ring
      have hdvd_rem : Δₑ ⊢[PRAAx] dvd (S g) (rem (e * S a) (S M)) :=
        (Division.rem_rem_of_mul hg_pos hMp eM).eqTrans
          (dvd_of_eq' hg_pos (w := e * S a') ((congrMul (.eqRefl e) ea).eqTrans hre))
      have hne : Δₑ ⊢[PRAAx] neg (rem (e * S a) (S M) ≐ S c) :=
        .impI (hncg.wk.impE (dvd_congr Prf.hyp0 hdvd_rem.wk))
      exact (cyclicHitBody_at e (S a) (S M) (S c)).eqTrans (eqb_of_ne hne)
    exact hzero.eqTrans hRHS.eqSymm

/-- Multiplying the step `a` by a unit `u` modulo `M` preserves `cyclicHitCount M a c`. -/
theorem cyclicHitCount_unit_mul {M u a c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] cyclicHitCount M (u * a) c ≐ cyclicHitCount M a c := by
  have hg := gcd_unit_mul_left (a := a) hM hu
  have hamt : Γ ⊢[PRAAx] amount (gcd (u * a) M) c ≐ amount (gcd a M) c := by
    unfold amount
    exact congrMul hg (Common.congrEqb (congrAp2 remF (.eqRefl c) hg) (.eqRefl zero))
  exact (cyclicHitCount_eq hM hc).eqTrans (hamt.eqTrans (cyclicHitCount_eq hM hc).eqSymm)

/-- The cyclic average `(1 / M) ∑_{e < M} [e · a mod M]` equals the subgroup average
`subgroupAverage M (quo M (gcd a M)) (gcd a M)`. -/
theorem cyclicAvg_eq_subgroupAverage (M a : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] cyclicAvg M a ≐ subgroupAverage M (quo M (gcd a M)) (gcd a M) := by
  have hMp := pos_of_one_le hM
  have hg_pos : Γ ⊢[PRAAx] gcd a M ≐ succ (pred (gcd a M)) := Gcd.gcd_positive_of_right hMp
  have eM : Γ ⊢[PRAAx] M ≐ gcd a M * quo M (gcd a M) := eq_of_dvd' hg_pos (gcd_dvd_at hg_pos).andE₂
  have hq1 : Γ ⊢[PRAAx] le one (quo M (gcd a M)) := Common.one_le_of_pos (pos_of_eq_mul hMp eM)
  refine packed_vectors_eq_of_entries M _ _ ⟨cyclicAvgBody, _, rfl⟩ ⟨subgroupAverageBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, eM, hq1]
    using [subst_cyclicAvg, subst_subgroupAverage, subst_quo, ↓subst_gcd]
  ipra_scope c sh Δ shifting [M, a]
  have hhit := cyclicHitCount_eq (a := a') hM hc
  have hL := cyclicAvg_at M' a' c hc
  have hR := subgroupAverage_at M' (quo M' (gcd a' M')) (gcd a' M') c hc
  have hmid : Δ ⊢[PRAAx] normalize (ZT.ofNat (cyclicHitCount M' a' c)) M' ≐
      normalize (ZT.ofNat (eqb (rem c (gcd a' M')) zero)) (quo M' (gcd a' M')) := by
    refine normalize_congr_cross hM hq1 ?_
    apply ZT.derive
    have he : Groth.ι (Q.mk Δ (cyclicHitCount M' a' c)) = Groth.ι (Q.mk Δ (amount (gcd a' M') c)) := natEq hhit
    have heM : Groth.ι (Q.mk Δ M') = Groth.ι (Q.mk Δ (gcd a' M' * quo M' (gcd a' M'))) := natEq eM
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    rw [he]
    unfold amount
    simp only [Q.mk_mul, map_mul]
    rw [heM]
    simp only [Q.mk_mul, map_mul]
    ring
  exact hL.eqTrans (hmid.eqTrans hR.eqSymm)

/-- The unnormalized cyclic sum equals `M` times the cyclic average. -/
theorem cyclicSum_eq_scale_cyclicAvg (M a : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] cyclicSum M a ≐ rationalScale M (natCode M) (cyclicAvg M a) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨cyclicSumBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM] using [subst_cyclicSum, subst_rationalScale, subst_natCode, subst_cyclicAvg]
  ipra_scope c sh Δ shifting [M, a]
  have hL := cyclicSum_at M' a' c hc
  have hR := (rational_scale_at M' (natCode M') (cyclicAvg M' a') c hc).eqTrans
    (multiply_congr (.eqRefl (natCode M')) (cyclicAvg_at M' a' c hc))
  have hcancel : Δ ⊢[PRAAx]
      multiply (natCode M') (normalize (ZT.ofNat (cyclicHitCount M' a' c)) M') ≐
      natCode (cyclicHitCount M' a' c) :=
    wellFormed_eq_of_represents (positive_product (le_refl one) hM) (le_refl one)
      (multiply_guard _ _)
      (normalize_well_formed (ZT.ofNat (cyclicHitCount M' a' c)) one (le_refl one))
      (represents_multiply _ _ _ _ _ _ (natCode_represents M')
        (normalize_preserves_value (ZT.ofNat (cyclicHitCount M' a' c)) M' hM))
      (natCode_represents (cyclicHitCount M' a' c))
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
        have hMeq : Groth.ι (Q.mk Δ M') = Groth.ι (Q.mk Δ (Syn.subst (fun i => var i.succ) M)) := rfl
        rw [hMeq]; ring)
  exact hL.eqTrans ((hR.eqTrans hcancel).eqSymm)

/-- Period-refinement embedding of a cyclic average yields a subgroup average at width `M * K`. -/
theorem embedVector_cyclicAvg (M K a : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] embedVector M K (cyclicAvg M a) ≐
      subgroupAverage (M * K) (quo M (gcd a M)) (gcd a M * K) := by
  have hMp := pos_of_one_le hM
  have hg_pos : Γ ⊢[PRAAx] gcd a M ≐ succ (pred (gcd a M)) := Gcd.gcd_positive_of_right hMp
  have hg1 : Γ ⊢[PRAAx] le one (gcd a M) := Common.one_le_of_pos hg_pos
  have eM : Γ ⊢[PRAAx] M ≐ quo M (gcd a M) * gcd a M :=
    (eq_of_dvd' hg_pos (gcd_dvd_at hg_pos).andE₂).eqTrans (mul_comm _ _)
  have hq1 : Γ ⊢[PRAAx] le one (quo M (gcd a M)) :=
    Common.one_le_of_pos (pos_of_eq_mul hMp (eM.eqTrans (mul_comm _ _)))
  have hcongr : Γ ⊢[PRAAx] embedVector M K (cyclicAvg M a) ≐
      embedVector M K (subgroupAverage M (quo M (gcd a M)) (gcd a M)) := by
    ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl M, .eqRefl K, cyclicAvg_eq_subgroupAverage M a hM] using [subst_embedVector]
  exact hcongr.eqTrans (embedVector_subgroupAverage M K (quo M (gcd a M)) (gcd a M) hK hq1 hg1)

/-- Cyclic orthogonality (trivial case `M ∣ a`): `E_{M*K} * embedVector M K (cyclicAvg M a) ≐ E_{M*K}`. -/
theorem cyclicAvg_mul_projector_dvd {M K a : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hdvd : Γ ⊢[PRAAx] rem a M ≐ zero) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicAvg M a)) ≐
      rationalProjector (M * K) := by
  have hMK : Γ ⊢[PRAAx] le one (M * K) := positive_product hM hK
  have hgM : Γ ⊢[PRAAx] gcd a M ≐ M := Gcd.gcd_of_dvd hdvd
  have hq1 : Γ ⊢[PRAAx] quo M (gcd a M) ≐ one :=
    (congrAp2 quoF (.eqRefl M) hgM).eqTrans
      (mul_right_cancel_one hM
        ((mul_comm _ M).eqTrans
          ((dvd_of_rem_eq_zero hM (LeanProofs.IPRA.dvd_refl M)).eqSymm.eqTrans (one_mul M).eqSymm)))
  have hsub : Γ ⊢[PRAAx] embedVector M K (cyclicAvg M a) ≐ rationalBasis (M * K) zero := by
    have h1 := embedVector_cyclicAvg M K a hM hK
    have h2 : Γ ⊢[PRAAx] subgroupAverage (M * K) (quo M (gcd a M)) (gcd a M * K) ≐
        subgroupAverage (M * K) one (M * K) := by
      ipra_congr (subgroupAverage (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl (M * K), hq1, congrMul hgM (.eqRefl K)] using [subst_subgroupAverage]
    exact h1.eqTrans (h2.eqTrans (subgroupAverage_one (M * K) hMK))
  have hcongr : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicAvg M a)) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (rationalBasis (M * K) zero) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), hsub]
      using [subst_rationalProduct, subst_cyclicTensor]
  exact hcongr.eqTrans (rationalProjector_basis_zero (M * K))

/-- Cyclic orthogonality (nontrivial case `M ∤ a`): `E_{M*K} * embedVector M K (cyclicAvg M a) ≐ 0`. -/
theorem cyclicAvg_mul_projector_not_dvd {M K a : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hndvd : Γ ⊢[PRAAx] neg (rem a M ≐ zero)) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicAvg M a)) ≐
      rationalZero (M * K) := by
  have hMp := pos_of_one_le hM
  have hg_pos : Γ ⊢[PRAAx] gcd a M ≐ succ (pred (gcd a M)) := Gcd.gcd_positive_of_right hMp
  have eM : Γ ⊢[PRAAx] M ≐ quo M (gcd a M) * gcd a M :=
    (eq_of_dvd' hg_pos (gcd_dvd_at hg_pos).andE₂).eqTrans (mul_comm _ _)
  have hq1 : Γ ⊢[PRAAx] le one (quo M (gcd a M)) :=
    Common.one_le_of_pos (pos_of_eq_mul hMp (eM.eqTrans (mul_comm _ _)))
  have hq2 : Γ ⊢[PRAAx] le two (quo M (gcd a M)) := by
    refine .orE (lt_or_eq_of_le hq1) Prf.hyp0 ?_
    have hgM : (one ≐ quo M (gcd a M)) :: Γ ⊢[PRAAx] gcd a M ≐ M :=
      ((one_mul (gcd a M)).eqSymm.eqTrans (congrMul Prf.hyp0 (.eqRefl _))).eqTrans eM.wk.eqSymm
    have hdvd : (one ≐ quo M (gcd a M)) :: Γ ⊢[PRAAx] dvd M a :=
      dvd_congr_left hgM (gcd_dvd_at hg_pos.wk).andE₁
    exact .botE _ (hndvd.wk.impE hdvd)
  have hemb : Γ ⊢[PRAAx] embedVector M K (cyclicAvg M a) ≐
      embedVector M K (subgroupAverage M (quo M (gcd a M)) (gcd a M)) := by
    ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl M, .eqRefl K, cyclicAvg_eq_subgroupAverage M a hM] using [subst_embedVector]
  have hcongr : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicAvg M a)) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (subgroupAverage M (quo M (gcd a M)) (gcd a M))) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), hemb]
      using [subst_rationalProduct, subst_cyclicTensor]
  exact hcongr.eqTrans (rationalProjector_annihilate_embedded_subgroup_right hM hK eM hq2)

/-- Unnormalized cyclic orthogonality (trivial case `M ∣ a`):
`E_{M*K} * embedVector M K (cyclicSum M a) ≐ M · E_{M*K}`. -/
theorem cyclicSum_mul_projector_dvd {M K a : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hdvd : Γ ⊢[PRAAx] rem a M ≐ zero) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicSum M a)) ≐
      rationalScale (M * K) (natCode M) (rationalProjector (M * K)) := by
  have he : Γ ⊢[PRAAx] embedVector M K (cyclicSum M a) ≐
      rationalScale (M * K) (natCode M) (embedVector M K (cyclicAvg M a)) :=
    (by ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl K, cyclicSum_eq_scale_cyclicAvg M a hM] using [subst_embedVector] :
      _ ⊢[PRAAx] _ ≐ _).eqTrans (embedVector_scale M K (natCode M) (cyclicAvg M a) hK)
  have h1 : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicSum M a)) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (rationalScale (M * K) (natCode M) (embedVector M K (cyclicAvg M a))) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), he]
      using [subst_rationalProduct, subst_cyclicTensor]
  have h2 := rational_product_scale_right (Γ := Γ) (cyclicTensor (M * K)) (M * K)
    (rationalProjector (M * K)) (natCode M) (embedVector M K (cyclicAvg M a))
  have h3 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode M)
        (rationalProduct (cyclicTensor (M * K)) (M * K)
          (rationalProjector (M * K)) (embedVector M K (cyclicAvg M a))) ≐
      rationalScale (M * K) (natCode M) (rationalProjector (M * K)) := by
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (natCode M), cyclicAvg_mul_projector_dvd hM hK hdvd]
      using [subst_rationalScale]
  exact h1.eqTrans (h2.eqTrans h3)

/-- Unnormalized cyclic orthogonality (nontrivial case `M ∤ a`):
`E_{M*K} * embedVector M K (cyclicSum M a) ≐ 0`. -/
theorem cyclicSum_mul_projector_not_dvd {M K a : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hndvd : Γ ⊢[PRAAx] neg (rem a M ≐ zero)) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicSum M a)) ≐
      rationalZero (M * K) := by
  have he : Γ ⊢[PRAAx] embedVector M K (cyclicSum M a) ≐
      rationalScale (M * K) (natCode M) (embedVector M K (cyclicAvg M a)) :=
    (by ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl K, cyclicSum_eq_scale_cyclicAvg M a hM] using [subst_embedVector] :
      _ ⊢[PRAAx] _ ≐ _).eqTrans (embedVector_scale M K (natCode M) (cyclicAvg M a) hK)
  have h1 : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (cyclicSum M a)) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (rationalScale (M * K) (natCode M) (embedVector M K (cyclicAvg M a))) := by
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), he]
      using [subst_rationalProduct, subst_cyclicTensor]
  have h2 := rational_product_scale_right (Γ := Γ) (cyclicTensor (M * K)) (M * K)
    (rationalProjector (M * K)) (natCode M) (embedVector M K (cyclicAvg M a))
  have h3 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode M)
        (rationalProduct (cyclicTensor (M * K)) (M * K)
          (rationalProjector (M * K)) (embedVector M K (cyclicAvg M a))) ≐
      rationalScale (M * K) (natCode M) (rationalZero (M * K)) := by
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (natCode M), cyclicAvg_mul_projector_not_dvd hM hK hndvd]
      using [subst_rationalScale]
  have h4 : Γ ⊢[PRAAx] rationalScale (M * K) (natCode M) (rationalZero (M * K)) ≐
      rationalZero (M * K) := by
    refine packed_vectors_eq_of_entries (M * K) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hc] using [subst_rationalScale, subst_natCode, subst_rationalZero]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let c : PTm (n + 1) := var 0
    let Δ := lt c (S M * S K) :: List.map Fm.shift Γ
    have hL : Δ ⊢[PRAAx]
        entry (rationalScale (S M * S K) (natCode (S M)) (rationalZero (S M * S K))) c ≐
        multiply (natCode (S M)) (natCode zero) :=
      (rational_scale_at (S M * S K) (natCode (S M)) (rationalZero (S M * S K)) c hc).eqTrans
        (multiply_congr (.eqRefl (natCode (S M))) (rational_zero_at (S M * S K) c hc))
    have hmul0 : Δ ⊢[PRAAx] multiply (natCode (S M)) (natCode zero) ≐ natCode zero :=
      wellFormed_eq_of_represents (positive_product (le_refl one) (le_refl one)) (le_refl one)
        (multiply_guard _ _)
        (normalize_well_formed (ZT.ofNat zero) one (le_refl one))
        (represents_multiply _ _ _ _ _ _ (natCode_represents _) (natCode_represents zero))
        (natCode_represents zero)
        (by
          apply ZT.derive
          simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
          ring)
    exact hL.eqTrans (hmul0.eqTrans (rational_zero_at (S M * S K) c hc).eqSymm)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

#print axioms subgroupAverage_one
#print axioms subgroupAverage_mul_subgroupAverage
#print axioms embedVector_subgroupAverage
#print axioms rationalProjector_annihilate_embedded_subgroup_left
#print axioms rationalProjector_annihilate_embedded_subgroup_right
#print axioms cyclicSum_at
#print axioms cyclicAvg_at
#print axioms cyclicHitCount_eq
#print axioms cyclicHitCount_unit_mul
#print axioms cyclicAvg_eq_subgroupAverage
#print axioms cyclicSum_eq_scale_cyclicAvg
#print axioms embedVector_cyclicAvg
#print axioms cyclicAvg_mul_projector_dvd
#print axioms cyclicAvg_mul_projector_not_dvd
#print axioms cyclicSum_mul_projector_dvd
#print axioms cyclicSum_mul_projector_not_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
