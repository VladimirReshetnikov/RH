import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusOrbitOrthogonality
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NaturalAffinePermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueMasks

/-! # Frobenius-orbit packets, period-refinement invariance, and primitive packet norm modulo `E_{M*K}`

Continues `FrobeniusOrbitOrthogonality.lean` and `single_place_packets.md`
(§§"Irreducible factors and cyclic sums" and "Rational arithmetic for the packets")
inside `Prf PRAAx`, with zero `GRH/` imports:

- Section A — Period-refinement of unit-invariant vectors (`4` theorems):
  `embedVector_unitInvariant`, `embedVector_unitInvariant_readout`,
  `embedVector_unitInvariant_conjugate`, `embedVector_unitInvariant_product`.
- Section B — Frobenius-orbit invariance, short-orbit scaling, and unit-exponent full orbits (`8` theorems):
  `frobHitCount_frob_mul`, `frobOrbitVec_frob_left`, `frobOrbitVec_frob_right`,
  `frobHitCount_periodic`, `frobOrbitVec_periodic`, `frobHitCount_unit_mul`,
  `unit_full_frob_orbit`, `unit_frobPairingAvg_mul_projector_same_orbit`.
- Section C — General masked Frobenius packets, unit-invariance, projected Gram matrix,
  and primitive (unit-mask) packet norm `m * φ(p^m - 1)` (`9` theorems):
  `frobPacketVec_at`, `frobPacketPairingAvg_at`, `frobPacketVec_unitInvariant`,
  `frobPacketPairingAvg_mul_projector`, `frobPacketPairingAvg_mul_projector_disjoint`,
  `unitMask_unitInvariant`, `unit_frobMatchSum_eq`, `unit_frobPacketGramCount_eq`,
  `unit_frobPacketPairingAvg_mul_projector`. -/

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
  (modSub subst_modSub modSub_lt rem_add_modSub rem_idem sum_rotate)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_pow_left coprime_mul_left coprime_mul_right gcd_comm_one gauss dvd_of_eq')
open LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks (unitMask subst_unitMask)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (inverseResidue subst_inverseResidue inverse_residue_mul)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add subst_add add_guard multiply subst_multiply multiply_guard)
open RationalAlgebra (add_congr multiply_congr positive_product)
open RationalDivision (rationalEq_of_eq)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalRepresentations (represents_add represents_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_congr)
open private frobHitBody frobMatchBody frobHitBody_at frobMatchBody_at from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusOrbitOrthogonality

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local substitution, modular, and rational helpers -/

private theorem congrPw {a a' m m' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] pw a m ≐ pw a' m' :=
  congrAp2 powF hm ha

private theorem subst_rem {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_pw_local {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_sumF_app {m k : ℕ} (σ : Fin m → PTm k) (f : PTm 2) (N x : PTm m) :
    Syn.subst σ (ap2 (sumF f) N x) = ap2 (sumF f) (Syn.subst σ N) (Syn.subst σ x) := by
  simp [subst_ap2]

private theorem subst_one_local {m k : ℕ} (σ : Fin m → PTm k) :
    Syn.subst σ (one : PTm m) = one := by
  simp [one]

private theorem subst_vec2 {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    (fun i => Syn.subst σ (![a, b] i)) = ![Syn.subst σ a, Syn.subst σ b] := by
  funext i; fin_cases i <;> rfl

private theorem subst_comp_fst_inst2 {k₁ : ℕ} (a b c : PTm k₁) (f : PTm 2) :
    Syn.subst (fun i => Syn.subst ![a, pairT b c] (![var 0, fstT (var 1)] i)) f =
      inst2 f a (fstT (pairT b c)) := by
  congr 1; funext i; fin_cases i <;> simp [Syn.subst_var, subst_fstT]

private theorem subst_vec2_comp {k₁ k₂ k₃ : ℕ} (σ₂ : Fin k₂ → PTm k₃)
    (σ₁ : Fin k₁ → PTm k₂) (a b : PTm k₁) :
    (fun i => Syn.subst σ₂ (Syn.subst σ₁ (![a, b] i))) =
      ![Syn.subst σ₂ (Syn.subst σ₁ a), Syn.subst σ₂ (Syn.subst σ₁ b)] := by
  funext i; fin_cases i <;> rfl

private theorem hss {m : ℕ} (t : PTm m) :
    Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) t) =
      Syn.subst (fun k => var k.succ.succ) t := by
  rw [Syn.subst_subst]; rfl

private theorem subst_rationalUnitInvariant_local {m k : ℕ} (σ : Fin m → PTm k) (P Y : PTm m) :
    (rationalUnitInvariant P Y).subst σ =
      rationalUnitInvariant (Syn.subst σ P) (Syn.subst σ Y) := by
  simp only [rationalUnitInvariant, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
    RationalArgmin.subst_rationalEq, subst_entry, rem, subst_ap2, PTm.subst_mul, Gcd.subst_gcd,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst,
    one, PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

private theorem subst_up_inst_shift_shift (c t : PTm n) :
    Syn.subst (Syn.up (Syn.inst c)) (Syn.shift (Syn.shift t)) = Syn.shift t := by
  simp only [Syn.shift, Syn.subst_subst]
  congr 1

private theorem subst_up_inst_shift_var0 (c : PTm n) :
    Syn.subst (Syn.up (Syn.inst c)) (Syn.shift (var 0)) = Syn.shift c := by
  simp [Syn.shift, Syn.subst_var, Syn.inst_zero]

private def maskUnitInv (W : PTm 2) (M x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
      gcd (var 0) (Syn.shift (Syn.shift M)) ≐ one ⟶
      inst2 W (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift M)))
        (Syn.shift (Syn.shift x)) ≐
      inst2 W (Syn.shift (var 0)) (Syn.shift (Syn.shift x))))

private theorem subst_maskUnitInv {m k : ℕ} (σ : Fin m → PTm k) (W : PTm 2) (M x : PTm m) :
    (maskUnitInv W M x).subst σ = maskUnitInv W (Syn.subst σ M) (Syn.subst σ x) := by
  simp only [maskUnitInv, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
    subst_rem, subst_inst2, PTm.subst_mul, subst_one_local,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem unitInvariant_at {M Y c u : PTm n}
    (hinv : Γ ⊢[PRAAx] rationalUnitInvariant M Y)
    (hc : Γ ⊢[PRAAx] lt c M) (hult : Γ ⊢[PRAAx] lt u M)
    (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (entry Y (rem (u * c) M)) (entry Y c) := by
  unfold rationalUnitInvariant at hinv
  have h1 := hinv.allE c
  have h1' : Γ ⊢[PRAAx] lt c M ⟶
      Fm.all (lt (var 0) (Syn.shift M) ⟶ gcd (var 0) (Syn.shift M) ≐ one ⟶
        RationalArgmin.rationalEq (entry (Syn.shift Y) (rem (var 0 * Syn.shift c) (Syn.shift M)))
          (entry (Syn.shift Y) (Syn.shift c))) := by
    simpa only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_rem, subst_entry, PTm.subst_mul, subst_one_local,
      RationalArgmin.subst_rationalEq, Syn.subst_var, Syn.up_zero,
      Syn.inst_zero, Syn.subst_inst_shift,
      subst_up_inst_shift_shift, subst_up_inst_shift_var0] using h1
  have h2 := (h1'.impE hc).allE u
  have h2' : Γ ⊢[PRAAx] lt u M ⟶ gcd u M ≐ one ⟶
      RationalArgmin.rationalEq (entry Y (rem (u * c) M)) (entry Y c) := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_rem, subst_entry, PTm.subst_mul, subst_one_local,
      RationalArgmin.subst_rationalEq, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h2
  exact (h2'.impE hult).impE hu

private theorem maskInvariant_at {W : PTm 2} {M x b u : PTm n}
    (hW : Γ ⊢[PRAAx] maskUnitInv W M x)
    (hb : Γ ⊢[PRAAx] lt b M) (hult : Γ ⊢[PRAAx] lt u M)
    (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] inst2 W (rem (u * b) M) x ≐ inst2 W b x := by
  unfold maskUnitInv at hW
  have h1 := hW.allE b
  have h1' : Γ ⊢[PRAAx] lt b M ⟶
      Fm.all (lt (var 0) (Syn.shift M) ⟶ gcd (var 0) (Syn.shift M) ≐ one ⟶
        inst2 W (rem (var 0 * Syn.shift b) (Syn.shift M)) (Syn.shift x) ≐
        inst2 W (Syn.shift b) (Syn.shift x)) := by
    simpa only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_rem, subst_inst2, PTm.subst_mul, subst_one_local,
      Syn.subst_var, Syn.up_zero,
      Syn.inst_zero, Syn.subst_inst_shift,
      subst_up_inst_shift_shift, subst_up_inst_shift_var0] using h1
  have h2 := (h1'.impE hb).allE u
  have h2' : Γ ⊢[PRAAx] lt u M ⟶ gcd u M ≐ one ⟶
      inst2 W (rem (u * b) M) x ≐ inst2 W b x := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, Gcd.subst_gcd,
      subst_rem, subst_inst2, PTm.subst_mul, subst_one_local,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h2
  exact (h2'.impE hult).impE hu

private theorem sum_mul_right_local (f : PTm 2) (N x c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (inst2 f (var 0) (fstT (var 1)) * sndT (var 1))) N (pairT x c) ≐
      ap2 (sumF f) N x * c := by
  ipra_induct N using [subst_sumF_app, subst_pairT]
  · exact (sum_zero _ _).eqTrans ((congrMul (sum_zero f x) (.eqRefl c)).eqTrans (zero_mul c)).eqSymm
  · ipra_step [ih] using [subst_sumF_app, subst_pairT]
    ipra_scope k sh Δ shifting [x, c]
    have hbody : Δ ⊢[PRAAx]
        inst2 (inst2 f (var 0) (fstT (var 1)) * sndT (var 1)) k (pairT x' c') ≐
        inst2 f k x' * c' := by
      simp only [inst2, PTm.subst_mul, subst_sndT, Syn.subst_subst, Syn.subst_var]
      rw [subst_comp_fst_inst2]
      exact congrMul (congrInst2 f (.eqRefl k) (fst_pair x' c')) (snd_pair x' c')
    exact (sum_succ' _ k _).eqTrans
      ((congrAdd ih hbody).eqTrans
        ((add_mul (ap2 (sumF f) k x') (inst2 f k x') c').eqSymm.eqTrans
          (congrMul (sum_succ' f k x').eqSymm (.eqRefl c'))))

private theorem sum_mul_left_local (f : PTm 2) (N x c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (sndT (var 1) * inst2 f (var 0) (fstT (var 1)))) N (pairT x c) ≐
      c * ap2 (sumF f) N x := by
  ipra_induct N using [subst_sumF_app, subst_pairT]
  · exact (sum_zero _ _).eqTrans ((congrMul (.eqRefl c) (sum_zero f x)).eqTrans (mul_zero c)).eqSymm
  · ipra_step [ih] using [subst_sumF_app, subst_pairT]
    ipra_scope k sh Δ shifting [x, c]
    have hbody : Δ ⊢[PRAAx]
        inst2 (sndT (var 1) * inst2 f (var 0) (fstT (var 1))) k (pairT x' c') ≐
        c' * inst2 f k x' := by
      simp only [inst2, PTm.subst_mul, subst_sndT, Syn.subst_subst, Syn.subst_var]
      rw [subst_comp_fst_inst2]
      exact congrMul (snd_pair x' c') (congrInst2 f (.eqRefl k) (fst_pair x' c'))
    exact (sum_succ' _ k _).eqTrans
      ((congrAdd ih hbody).eqTrans
        ((mul_add c' (ap2 (sumF f) k x') (inst2 f k x')).eqSymm.eqTrans
          (congrMul (.eqRefl c') (sum_succ' f k x').eqSymm)))

private theorem pos_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le ha

private theorem split_at_lt {M k : PTm n} (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] M ≐ k + one + monus M (succ k) :=
  (eq_add_of_le hk).eqTrans (by ipra_ring)

private theorem eqb_symm (x y : PTm n) : Γ ⊢[PRAAx] eqb x y ≐ eqb y x :=
  .orE (eq_or_ne x y)
    ((eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq Prf.hyp0.eqSymm).eqSymm)
    ((eqb_of_ne Prf.hyp0).eqTrans
      (eqb_of_ne (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))).eqSymm)

private theorem rem_pw_mul {p m M q : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rem (pw p (m * q)) M ≐ rem one M := by
  have hMp := pos_of_one_le hM
  ipra_induct q using [subst_rem, subst_pw_local]
  · exact congrAp2 remF ((congrPw (.eqRefl p) (mul_zero m)).eqTrans (pw_zero p)) (.eqRefl M)
  · ipra_step [ih] with [hpM, hMp] using [subst_rem, subst_pw_local]
    ipra_scope q sh Δ shifting [p, m, M]
    have h1 : Δ ⊢[PRAAx] pw p' (m' * succ q) ≐ pw p' (m' * q) * pw p' m' :=
      (congrPw (.eqRefl p') (mul_succ m' q)).eqTrans (pw_add p' (m' * q) m')
    have hpM_rem : Δ ⊢[PRAAx] rem (pw p' m') M' ≐ rem one M' :=
      (rem_idem hMp).eqSymm.eqTrans (congrAp2 remF hpM (.eqRefl M'))
    have h3 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp
      (x := pw p' (m' * q)) (y := one) (x' := pw p' m') (y' := one) ih hpM_rem
    have h4 := congrAp2 (Γ := Δ) remF (one_mul one) (.eqRefl M')
    exact (congrAp2 remF h1 (.eqRefl M')).eqTrans (h3.eqTrans h4)

private theorem rem_pw_mod {p m M k : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rem (pw p k) M ≐ rem (pw p (rem k m)) M := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  have hk_eq := (div_mod_at (x := k) hmp).andE₁
  have hpw := (congrPw (.eqRefl p) hk_eq).eqTrans (pw_add p (m * quo k m) (rem k m))
  have hmul := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
    (x := pw p (m * quo k m)) (y := one) (x' := pw p (rem k m)) (y' := pw p (rem k m))
    (rem_pw_mul (q := quo k m) hM hpM) (.eqRefl (rem (pw p (rem k m)) M))
  exact (congrAp2 remF hpw (.eqRefl M)).eqTrans
    (hmul.eqTrans (congrAp2 remF (one_mul (pw p (rem k m))) (.eqRefl M)))

private theorem rem_mul_unit_cancel {M u x y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (heq : Γ ⊢[PRAAx] rem (u * x) M ≐ rem (u * y) M) :
    Γ ⊢[PRAAx] rem x M ≐ rem y M := by
  have hMp := pos_of_one_le hM
  have hinv := inverse_residue_mul u M hMp hu
  have hmul := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
    (x := inverseResidue u M) (y := inverseResidue u M)
    (x' := u * x) (y' := u * y) (.eqRefl _) heq
  have hside : ∀ z : PTm n,
      Γ ⊢[PRAAx] rem (inverseResidue u M * (u * z)) M ≐ rem z M := fun z =>
    (congrAp2 remF (mul_assoc (inverseResidue u M) u z).eqSymm (.eqRefl M)).eqTrans
      ((Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
          (x := inverseResidue u M * u) (y := one) (x' := z) (y' := z)
          hinv (.eqRefl _)).eqTrans
        (congrAp2 remF (one_mul z) (.eqRefl M)))
  exact (hside x).eqSymm.eqTrans (hmul.eqTrans (hside y))

private theorem rem_mul_unit_eq_eqb {M u x y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] eqb (rem (u * x) M) (rem (u * y) M) ≐ eqb (rem x M) (rem y M) := by
  have hMp := pos_of_one_le hM
  refine .orE (eq_or_ne (rem x M) (rem y M)) ?_ ?_
  · have heq_u := Foundations.ChineseRemainder.rem_mul_congr_both
      (Γ := (rem x M ≐ rem y M) :: Γ) hMp.wk
      (x := u) (y := u) (x' := x) (y' := y) (.eqRefl _) Prf.hyp0
    exact (eqb_of_eq heq_u).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have hne0 : (neg (rem x M ≐ rem y M)) :: Γ ⊢[PRAAx] neg (rem x M ≐ rem y M) := Prf.hyp0
    have hne_u : (neg (rem x M ≐ rem y M)) :: Γ ⊢[PRAAx]
        neg (rem (u * x) M ≐ rem (u * y) M) :=
      .impI (hne0.wk.impE (rem_mul_unit_cancel hM.wk.wk hu.wk.wk Prf.hyp0))
    exact (eqb_of_ne hne_u).eqTrans (eqb_of_ne hne0).eqSymm

private theorem rem_mul_pw_mul_eq {M p d q e : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hper : Γ ⊢[PRAAx] rem (e * pw p d) M ≐ rem e M) :
    Γ ⊢[PRAAx] rem (e * pw p (d * q)) M ≐ rem e M := by
  have hMp := pos_of_one_le hM
  ipra_induct q using [subst_rem, subst_pw_local]
  · exact congrAp2 remF ((congrMul (.eqRefl e) ((congrPw (.eqRefl p) (mul_zero d)).eqTrans (pw_zero p))).eqTrans (Common.mul_one_right e)) (.eqRefl M)
  · ipra_step [ih] with [hMp, hper] using [subst_rem, subst_pw_local]
    ipra_scope q sh Δ shifting [M, p, d, e]
    have h1 : Δ ⊢[PRAAx] e' * pw p' (d' * succ q) ≐ (e' * pw p' (d' * q)) * pw p' d' :=
      (congrMul (.eqRefl e') ((congrPw (.eqRefl p') (mul_succ d' q)).eqTrans (pw_add p' (d' * q) d'))).eqTrans
        (mul_assoc e' (pw p' (d' * q)) (pw p' d')).eqSymm
    have h2 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp
      (x := e' * pw p' (d' * q)) (y := e') (x' := pw p' d') (y' := pw p' d')
      ih (.eqRefl _)
    exact (congrAp2 remF h1 (.eqRefl M')).eqTrans (h2.eqTrans hper)

private theorem normalize_add_nat (a b M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] add (normalize (ZT.ofNat a) M) (normalize (ZT.ofNat b) M) ≐
      normalize (ZT.ofNat (a + b)) M :=
  wellFormed_eq_of_represents (positive_product hM hM) hM
    (add_guard _ _) (normalize_well_formed _ _ hM)
    (represents_add _ _ _ _ _ _ (normalize_preserves_value _ _ hM) (normalize_preserves_value _ _ hM))
    (normalize_preserves_value _ _ hM)
    (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, Q.mk_add, map_mul, map_add]
      ring)

private theorem multiply_natCode_normalize (w a M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] multiply (natCode w) (normalize (ZT.ofNat a) M) ≐
      normalize (ZT.ofNat (w * a)) M :=
  wellFormed_eq_of_represents (positive_product (le_refl one) hM) hM
    (multiply_guard _ _) (normalize_well_formed _ _ hM)
    (represents_multiply _ _ _ _ _ _ (natCode_represents w) (normalize_preserves_value _ _ hM))
    (normalize_preserves_value _ _ hM)
    (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_succ, Q.mk_zero,
        map_mul, map_add, map_one, map_zero]
      ring)

private theorem rationalScale_zero_vec (M X : PTm n) :
    Γ ⊢[PRAAx] rationalScale M (natCode zero) X ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalScale, subst_natCode, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := rational_scale_at (S M) (natCode zero) (S X) c hc
  have hmul0 : Δ ⊢[PRAAx] multiply (natCode zero) (entry (S X) c) ≐ natCode zero :=
    wellFormed_eq_of_represents (positive_product (le_refl one) (RationalArgmin.denominator_positive _))
      (le_refl one) (multiply_guard _ _)
      (normalize_well_formed (ZT.ofNat zero) one (le_refl one))
      (represents_multiply _ _ _ _ _ _ (natCode_represents zero)
        (RationalRepresentations.represents_self _))
      (natCode_represents zero)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
        ring)
  exact hL.eqTrans (hmul0.eqTrans (rational_zero_at (S M) c hc).eqSymm)

private theorem rationalAdd_scale_mul (M a b : PTm n) (E : PTm n) :
    Γ ⊢[PRAAx] rationalAdd M (rationalScale M (natCode a) E) (rationalScale M (natCode b) E) ≐
      rationalScale M (natCode (a + b)) E := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_add, subst_rationalAdd, subst_rationalScale, subst_natCode]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := (rational_add_at (S M) (rationalScale (S M) (natCode (S a)) (S E))
      (rationalScale (S M) (natCode (S b)) (S E)) c hc).eqTrans
    (add_congr (rational_scale_at (S M) (natCode (S a)) (S E) c hc)
      (rational_scale_at (S M) (natCode (S b)) (S E) c hc))
  have hR := rational_scale_at (S M) (natCode (S a + S b)) (S E) c hc
  have hrepE := RationalRepresentations.represents_self (Γ := Δ) (entry (S E) c)
  have hD := RationalArgmin.denominator_positive (Γ := Δ) (entry (S E) c)
  have hD1 := positive_product (le_refl one) hD
  have heq : Δ ⊢[PRAAx]
      add (multiply (natCode (S a)) (entry (S E) c)) (multiply (natCode (S b)) (entry (S E) c)) ≐
      multiply (natCode (S a + S b)) (entry (S E) c) :=
    wellFormed_eq_of_represents (positive_product hD1 hD1) hD1
      (add_guard _ _) (multiply_guard _ _)
      (represents_add _ _ _ _ _ _
        (represents_multiply _ _ _ _ _ _ (natCode_represents (S a)) hrepE)
        (represents_multiply _ _ _ _ _ _ (natCode_represents (S b)) hrepE))
      (represents_multiply _ _ _ _ _ _ (natCode_represents (S a + S b)) hrepE)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, Q.mk_add, Q.mk_succ, Q.mk_zero,
          map_mul, map_add, map_one, map_zero]
        ring)
  exact hL.eqTrans (heq.eqTrans hR.eqSymm)

private theorem rationalScale_mul_scale (M a b : PTm n) (E : PTm n) :
    Γ ⊢[PRAAx] rationalScale M (natCode a) (rationalScale M (natCode b) E) ≐
      rationalScale M (natCode (a * b)) E := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalScale, subst_natCode]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := (rational_scale_at (S M) (natCode (S a)) (rationalScale (S M) (natCode (S b)) (S E)) c hc).eqTrans
    (multiply_congr (.eqRefl _) (rational_scale_at (S M) (natCode (S b)) (S E) c hc))
  have hR := rational_scale_at (S M) (natCode (S a * S b)) (S E) c hc
  have hrepE := RationalRepresentations.represents_self (Γ := Δ) (entry (S E) c)
  have hD := RationalArgmin.denominator_positive (Γ := Δ) (entry (S E) c)
  have hD1 := positive_product (le_refl one) hD
  have heq : Δ ⊢[PRAAx]
      multiply (natCode (S a)) (multiply (natCode (S b)) (entry (S E) c)) ≐
      multiply (natCode (S a * S b)) (entry (S E) c) :=
    wellFormed_eq_of_represents (positive_product (le_refl one) hD1) hD1
      (multiply_guard _ _) (multiply_guard _ _)
      (represents_multiply _ _ _ _ _ _ (natCode_represents (S a))
        (represents_multiply _ _ _ _ _ _ (natCode_represents (S b)) hrepE))
      (represents_multiply _ _ _ _ _ _ (natCode_represents (S a * S b)) hrepE)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_succ, Q.mk_zero,
          map_mul, map_add, map_one, map_zero]
        ring)
  exact hL.eqTrans (heq.eqTrans hR.eqSymm)

private theorem frobHitCount_congr_b {M p m b₁ b₂ e c : PTm n}
    (h : Γ ⊢[PRAAx] rem (b₁ * e) M ≐ rem (b₂ * e) M) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] frobHitCount M p m b₁ e c ≐ frobHitCount M p m b₂ e c := by
  have hMp := pos_of_one_le hM
  unfold frobHitCount
  refine sum_congr_bounded frobHitBody frobHitBody _ _ m ?_
  ipra_enter [hi] with [hM, hMp, h] using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 1) := var 0
  let Δ := lt i (S m) :: List.map Fm.shift Γ
  have hrm := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp
    (x := S b₁ * S e) (y := S b₂ * S e) (x' := pw (S p) i) (y' := pw (S p) i) h (.eqRefl _)
  exact (frobHitBody_at (S M) (S p) (S b₁) (S e) (S c) i).eqTrans
    ((Common.congrEqb hrm (.eqRefl _)).eqTrans
      (frobHitBody_at (S M) (S p) (S b₂) (S e) (S c) i).eqSymm)

private theorem frobHitCount_rem_b {M p m b e c : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] frobHitCount M p m (rem b M) e c ≐ frobHitCount M p m b e c := by
  have hMp := pos_of_one_le hM
  exact frobHitCount_congr_b
    (Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
      (x := rem b M) (y := b) (x' := e) (y' := e) (rem_idem hMp) (.eqRefl _)) hM

private theorem frobHitCount_congr_args {M p m b₁ b₂ e₁ e₂ c : PTm n}
    (h : Γ ⊢[PRAAx] b₁ * e₁ ≐ b₂ * e₂) :
    Γ ⊢[PRAAx] frobHitCount M p m b₁ e₁ c ≐ frobHitCount M p m b₂ e₂ c := by
  unfold frobHitCount
  refine sum_congr_bounded frobHitBody frobHitBody _ _ m ?_
  ipra_enter [hi] with [h] using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 1) := var 0
  exact (frobHitBody_at (S M) (S p) (S b₁) (S e₁) (S c) i).eqTrans
    ((Common.congrEqb (congrAp2 remF (congrMul h (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqTrans
      (frobHitBody_at (S M) (S p) (S b₂) (S e₂) (S c) i).eqSymm)

/-! ## Section A — Period-refinement of unit-invariant vectors -/

/-- Period-refinement preserves `rationalUnitInvariant`: if `Y` is unit-invariant at
period `M`, then `embedVector M K Y` is unit-invariant at period `M * K`. -/
theorem embedVector_unitInvariant {M K Y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hinv : Γ ⊢[PRAAx] rationalUnitInvariant M Y) :
    Γ ⊢[PRAAx] rationalUnitInvariant (M * K) (embedVector M K Y) := by
  have hMp := pos_of_one_le hM
  have hKp := pos_of_one_le hK
  unfold rationalUnitInvariant
  ipra_enter [hc] with [hM, hMp, hK, hKp, hinv]
    using [subst_embedVector, subst_rem, Gcd.subst_gcd, RationalArgmin.subst_rationalEq,
      subst_rationalUnitInvariant_local]
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ1 := lt c (S1 M * S1 K) :: List.map Fm.shift Γ
  ipra_enter [hu, hcop] with [hM, hMp, hK, hKp, hinv, hc]
    using [subst_embedVector, subst_rem, Gcd.subst_gcd, RationalArgmin.subst_rationalEq,
      subst_rationalUnitInvariant_local]
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let u : PTm (n + 1 + 1) := var 0
  let M2 := S2 (S1 M); let K2 := S2 (S1 K); let Y2 := S2 (S1 Y); let c2 := S2 c
  let Δ2 := (gcd u (M2 * K2) ≐ one) :: lt u (M2 * K2) :: lt c2 (M2 * K2) :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hcop_M : Δ2 ⊢[PRAAx] gcd u M2 ≐ one :=
    Gcd.coprime_divisors hcop (LeanProofs.IPRA.dvd_refl u)
      (dvd_of_multiple (.eqRefl (M2 * K2)))
  have hcop_K : Δ2 ⊢[PRAAx] gcd u K2 ≐ one :=
    Gcd.coprime_divisors hcop (LeanProofs.IPRA.dvd_refl u)
      (dvd_of_multiple (mul_comm M2 K2))
  have hMKp : Δ2 ⊢[PRAAx] M2 * K2 ≐ succ (pred (M2 * K2)) :=
    pos_of_one_le (positive_product hM hK)
  refine .orE (eq_or_ne (rem c2 K2) zero) ?_ ?_
  · let Δt := (rem c2 K2 ≐ zero) :: Δ2
    let q := quo c2 K2
    have hc_eq : Δt ⊢[PRAAx] c2 ≐ q * K2 :=
      ((div_mod_at (x := c2) hKp.wk).andE₁.eqTrans
        ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))).eqTrans (mul_comm K2 q)
    have hq_lt : Δt ⊢[PRAAx] lt q M2 := by
      refine .orE (lt_or_le q M2) Prf.hyp0 ?_
      have hge : (le M2 q) :: Δt ⊢[PRAAx] le (M2 * K2) (q * K2) := mul_le_mul_right K2 Prf.hyp0
      exact .botE _ (lt_irrefl (M2 * K2) .bot (lt_of_le_of_lt hge (le_congr (congrSucc hc_eq.wk) (.eqRefl _) hc.wk.wk)))
    have huc_eq : Δt ⊢[PRAAx] rem (u * c2) (M2 * K2) ≐ rem (u * q) M2 * K2 :=
      (congrAp2 remF ((congrMul (.eqRefl u) hc_eq).eqTrans (mul_assoc u q K2).eqSymm)
        (.eqRefl (M2 * K2))).eqTrans (Division.rem_scale_right K2 (u * q) M2)
    have hL : Δt ⊢[PRAAx] entry (embedVector M2 K2 Y2) (rem (u * c2) (M2 * K2)) ≐
        RationalArithmetic.recode (entry Y2 (rem (u * q) M2)) :=
      (entry_congr (.eqRefl _) huc_eq).eqTrans
        (embedVector_at_mul M2 K2 Y2 (rem (u * q) M2) hK.wk (div_mod_at hMp.wk).andE₂)
    have hR : Δt ⊢[PRAAx] entry (embedVector M2 K2 Y2) c2 ≐
        RationalArithmetic.recode (entry Y2 q) :=
      (entry_congr (.eqRefl _) hc_eq).eqTrans (embedVector_at_mul M2 K2 Y2 q hK.wk hq_lt)
    let u' := rem u M2
    have hu'_lt : Δt ⊢[PRAAx] lt u' M2 := (div_mod_at hMp.wk).andE₂
    have hu'_cop : Δt ⊢[PRAAx] gcd u' M2 ≐ one := (Gcd.gcd_rem u M2).eqTrans hcop_M.wk
    have hinv_spec : Δt ⊢[PRAAx]
        RationalArgmin.rationalEq (entry Y2 (rem (u' * q) M2)) (entry Y2 q) :=
      unitInvariant_at hinv.wk hq_lt hu'_lt hu'_cop
    have huq_eq : Δt ⊢[PRAAx] rem (u' * q) M2 ≐ rem (u * q) M2 :=
      Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δt) hMp.wk
        (x := u') (y := u) (x' := q) (y' := q) (rem_idem hMp.wk) (.eqRefl _)
    have hreq : Δt ⊢[PRAAx]
        RationalArgmin.rationalEq (entry Y2 (rem (u * q) M2)) (entry Y2 q) := by
      have he := entry_congr (.eqRefl Y2) huq_eq
      exact (RationalDivision.rationalEq_trans (RationalDivision.rationalEq_of_eq he.eqSymm) hinv_spec)
    exact RationalDivision.rationalEq_trans (RationalDivision.rationalEq_of_eq hL)
      (RationalDivision.rationalEq_trans (RationalDivision.rationalEq_recode _)
        (RationalDivision.rationalEq_trans hreq
          (RationalDivision.rationalEq_trans (RationalDivision.rationalEq_symm (RationalDivision.rationalEq_recode _))
            (RationalDivision.rationalEq_of_eq hR.eqSymm))))
  · let Δf := (neg (rem c2 K2 ≐ zero)) :: Δ2
    have hnd : Δf ⊢[PRAAx] neg (rem (rem (u * c2) (M2 * K2)) K2 ≐ zero) := by
      refine .impI ?_
      have hr : (rem (rem (u * c2) (M2 * K2)) K2 ≐ zero) :: Δf ⊢[PRAAx]
          rem (u * c2) K2 ≐ zero :=
        (Division.rem_rem_of_mul hKp.wk.wk hMKp.wk.wk (mul_comm M2 K2)).eqSymm.eqTrans Prf.hyp0
      have hc0 := gauss hKp.wk.wk (gcd_comm_one hKp.wk.wk hcop_K.wk.wk) hr
      exact Prf.hyp1.impE hc0
    have hL := embedVector_at_nonmul M2 K2 Y2 (rem (u * c2) (M2 * K2))
      (div_mod_at hMKp.wk).andE₂ hnd
    have hR := embedVector_at_nonmul M2 K2 Y2 c2 hc.wk Prf.hyp0
    exact rationalEq_of_eq (hL.eqTrans hR.eqSymm)

/-- Projected readout of an embedded unit-invariant vector modulo `E_{M*K}`. -/
theorem embedVector_unitInvariant_readout {M K Y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hinv : Γ ⊢[PRAAx] rationalUnitInvariant M Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K Y) ≐
      rationalScale (M * K) (projectorReadout (M * K) (embedVector M K Y))
        (rationalProjector (M * K)) :=
  projector_unit_invariant_readout_left (positive_product hM hK)
    (embedVector_unitInvariant hM hK hinv)

/-- Conjugation fixes the projection of an embedded unit-invariant vector modulo `E_{M*K}`. -/
theorem embedVector_unitInvariant_conjugate {M K Y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hinv : Γ ⊢[PRAAx] rationalUnitInvariant M Y) :
    Γ ⊢[PRAAx] cyclicConjugate (M * K)
        (rationalProduct (cyclicTensor (M * K)) (M * K)
          (rationalProjector (M * K)) (embedVector M K Y)) ≐
      rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K Y) :=
  projector_unit_invariant_conjugate (positive_product hM hK)
    (embedVector_unitInvariant hM hK hinv)

/-- Product of two projected embedded unit-invariant vectors scales `E_{M*K}` by the product
of their projector readouts. -/
theorem embedVector_unitInvariant_product {M K X Y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hX : Γ ⊢[PRAAx] rationalUnitInvariant M X)
    (hY : Γ ⊢[PRAAx] rationalUnitInvariant M Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProduct (cyclicTensor (M * K)) (M * K)
          (rationalProjector (M * K)) (embedVector M K X))
        (rationalProduct (cyclicTensor (M * K)) (M * K)
          (rationalProjector (M * K)) (embedVector M K Y)) ≐
      rationalScale (M * K)
        (multiply (projectorReadout (M * K) (embedVector M K X))
          (projectorReadout (M * K) (embedVector M K Y)))
        (rationalProjector (M * K)) :=
  projector_unit_invariant_product (positive_product hM hK)
    (embedVector_unitInvariant hM hK hX) (embedVector_unitInvariant hM hK hY)

/-! ## Section B — Frobenius-orbit invariance, short-orbit scaling, and unit-exponent orbits -/

/-- Shifting `b` by Frobenius `p` preserves `frobHitCount` whenever `p^m ≡ 1 (mod M)`. -/
theorem frobHitCount_frob_mul {M p m b e c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] frobHitCount M p m (b * p) e c ≐ frobHitCount M p m b e c := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  let pl := pairT (pairT M p) (pairT (pairT b e) c)
  have hrot := (sum_rotate frobHitBody hmp one pl).eqSymm
  have hcongr : Γ ⊢[PRAAx]
      ap2 (sumF (Syn.subst ![rem (fstT (var 1) + var 0) (fstT (sndT (var 1))), sndT (sndT (var 1))] frobHitBody))
        m (pairT one (pairT m pl)) ≐
      frobHitCount M p m (b * p) e c := by
    refine sum_congr_bounded _ frobHitBody _ _ m ?_
    ipra_enter [hi] with [hM, hMp, hm, hmp, hpM]
      using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let i : PTm (n + 1) := var 0
    let Δ := lt i (S m) :: List.map Fm.shift Γ
    have hpw : Δ ⊢[PRAAx]
        rem (pw (S p) (rem (one + i) (S m))) (S M) ≐
        rem (S p * pw (S p) i) (S M) :=
      (rem_pw_mod (Γ := Δ) (k := one + i) hM hm hpM).eqSymm.eqTrans
        (congrAp2 remF ((pw_add (S p) one i).eqTrans
          (congrMul (pw_one (S p)) (.eqRefl _))) (.eqRefl (S M)))
    have hmul : Δ ⊢[PRAAx]
        rem (S b * S e * pw (S p) (rem (one + i) (S m))) (S M) ≐
        rem (S b * S p * S e * pw (S p) i) (S M) := by
      have h1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp
        (x := S b * S e) (y := S b * S e)
        (x' := pw (S p) (rem (one + i) (S m))) (y' := S p * pw (S p) i)
        (.eqRefl _) hpw
      have hre : Δ ⊢[PRAAx] S b * S e * (S p * pw (S p) i) ≐ S b * S p * S e * pw (S p) i := by
        ipra_ring
      exact h1.eqTrans (congrAp2 remF hre (.eqRefl (S M)))
    have hL : Δ ⊢[PRAAx]
        inst2 (Syn.subst ![rem (fstT (var 1) + var 0) (fstT (sndT (var 1))), sndT (sndT (var 1))] frobHitBody)
          i (pairT one (pairT (S m) (S pl))) ≐
        eqb (rem (S b * S e * pw (S p) (rem (one + i) (S m))) (S M)) (S c) := by
      simp only [S, pl, subst_pairT]
      ipra_eval [frobHitBody, subst_rem, subst_pw_local, subst_eqb]
    exact hL.eqTrans ((Common.congrEqb hmul (.eqRefl _)).eqTrans
      (frobHitBody_at (S M) (S p) (S b * S p) (S e) (S c) i).eqSymm)
  exact hcongr.eqSymm.eqTrans hrot.eqSymm

/-- Left Frobenius invariance: `F_{b·p}(e) ≐ F_b(e)` when `p^m ≡ 1 (mod M)`. -/
theorem frobOrbitVec_frob_left {M p m b e : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] frobOrbitVec M p m (b * p) e ≐ frobOrbitVec M p m b e := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hm, hpM] using [subst_frobOrbitVec]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  exact (frobOrbitVec_at (S M) (S p) (S m) (S b * S p) (S e) c hc).eqTrans
    ((natCode_congr (frobHitCount_frob_mul hM hm hpM)).eqTrans
      (frobOrbitVec_at (S M) (S p) (S m) (S b) (S e) c hc).eqSymm)

/-- Right Frobenius invariance: `F_b(e·p) ≐ F_b(e)` when `p^m ≡ 1 (mod M)`. -/
theorem frobOrbitVec_frob_right {M p m b e : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] frobOrbitVec M p m b (e * p) ≐ frobOrbitVec M p m b e := by
  have hcomm : Γ ⊢[PRAAx] frobOrbitVec M p m b (e * p) ≐ frobOrbitVec M p m (b * p) e := by
    refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hc] using [subst_frobOrbitVec]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let c : PTm (n + 1) := var 0
    let Δ := lt c (S M) :: List.map Fm.shift Γ
    have hre : Δ ⊢[PRAAx] S b * (S e * S p) ≐ S b * S p * S e := by ipra_ring
    exact (frobOrbitVec_at (S M) (S p) (S m) (S b) (S e * S p) c hc).eqTrans
      ((natCode_congr (frobHitCount_congr_args hre)).eqTrans
        (frobOrbitVec_at (S M) (S p) (S m) (S b * S p) (S e) c hc).eqSymm)
  exact hcomm.eqTrans (frobOrbitVec_frob_left hM hm hpM)

/-- Short-orbit repetition on `frobHitCount`: when `e · p^d ≡ e (mod M)`,
`frobHitCount M p (d * q) b e c ≐ q * frobHitCount M p d b e c`. -/
theorem frobHitCount_periodic {M p d q b e c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hper : Γ ⊢[PRAAx] rem (e * pw p d) M ≐ rem e M) :
    Γ ⊢[PRAAx] frobHitCount M p (d * q) b e c ≐ q * frobHitCount M p d b e c := by
  have hMp := pos_of_one_le hM
  ipra_induct q using [subst_frobHitCount]
  · unfold frobHitCount
    exact (congrAp2 (sumF frobHitBody) (mul_zero d) (.eqRefl _)).eqTrans
      ((sum_zero _ _).eqTrans (zero_mul _).eqSymm)
  · ipra_step [ih] with [hM, hMp, hper] using [subst_frobHitCount]
    ipra_scope q sh Δ shifting [M, p, d, b, e, c]
    have hsp : Δ ⊢[PRAAx]
        ap2 (sumF frobHitBody) (d' * succ q) (pairT (pairT M' p') (pairT (pairT b' e') c')) ≐
        ap2 (sumF frobHitBody) (d' * q) (pairT (pairT M' p') (pairT (pairT b' e') c')) +
          ap2 (sumF (offB frobHitBody)) d' (pairT (d' * q) (pairT (pairT M' p') (pairT (pairT b' e') c'))) :=
      (congrAp2 (sumF frobHitBody) (mul_succ d' q) (.eqRefl _)).eqTrans
        (sum_split frobHitBody (d' * q) d' (pairT (pairT M' p') (pairT (pairT b' e') c')))
    have htail : Δ ⊢[PRAAx]
        ap2 (sumF (offB frobHitBody)) d'
          (pairT (d' * q) (pairT (pairT M' p') (pairT (pairT b' e') c'))) ≐
        frobHitCount M' p' d' b' e' c' := by
      unfold frobHitCount
      refine sum_congr_bounded (offB frobHitBody) frobHitBody _ _ d' ?_
      ipra_enter [hj] with [hM, hMp, hper]
        using [subst_inst2, subst_pairT, subst_rem, subst_pw_local]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let j : PTm (n + 1 + 1) := var 0
      let Δj := lt j (S2 d') :: List.map Fm.shift Δ
      have hpw_per := rem_mul_pw_mul_eq (Γ := Δj) (q := S2 q) hM hper
      have hmul : Δj ⊢[PRAAx]
          rem (S2 b' * S2 e' * pw (S2 p') (S2 d' * S2 q + j)) (S2 M') ≐
          rem (S2 b' * S2 e' * pw (S2 p') j) (S2 M') := by
        have hre : Δj ⊢[PRAAx]
            S2 b' * S2 e' * pw (S2 p') (S2 d' * S2 q + j) ≐
            S2 b' * ((S2 e' * pw (S2 p') (S2 d' * S2 q)) * pw (S2 p') j) :=
          (congrMul (.eqRefl _) (pw_add (S2 p') (S2 d' * S2 q) j)).eqTrans (by ipra_ring)
        have h1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δj) hMp
          (x := S2 e' * pw (S2 p') (S2 d' * S2 q)) (y := S2 e')
          (x' := pw (S2 p') j) (y' := pw (S2 p') j) hpw_per (.eqRefl _)
        have h2 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δj) hMp
          (x := S2 b') (y := S2 b')
          (x' := (S2 e' * pw (S2 p') (S2 d' * S2 q)) * pw (S2 p') j)
          (y' := S2 e' * pw (S2 p') j) (.eqRefl _) h1
        exact (congrAp2 remF hre (.eqRefl _)).eqTrans
          (h2.eqTrans (congrAp2 remF (mul_assoc (S2 b') (S2 e') (pw (S2 p') j)).eqSymm (.eqRefl _)))
      have hoff : Δj ⊢[PRAAx]
          inst2 (offB frobHitBody) j
            (pairT (S2 d' * S2 q) (pairT (pairT (S2 M') (S2 p')) (pairT (pairT (S2 b') (S2 e')) (S2 c')))) ≐
          eqb (rem (S2 b' * S2 e' * pw (S2 p') (S2 d' * S2 q + j)) (S2 M')) (S2 c') := by
        simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
          PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (congrInst2 frobHitBody (congrAdd (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)).eqTrans
          (frobHitBody_at (S2 M') (S2 p') (S2 b') (S2 e') (S2 c') (S2 d' * S2 q + j))
      exact hoff.eqTrans ((Common.congrEqb hmul (.eqRefl _)).eqTrans
        (frobHitBody_at (S2 M') (S2 p') (S2 b') (S2 e') (S2 c') j).eqSymm)
    exact hsp.eqTrans ((congrAdd (ih.eqTrans (mul_comm q _)) htail).eqTrans
      ((mul_succ (frobHitCount M' p' d' b' e' c') q).eqSymm.eqTrans
        (mul_comm (frobHitCount M' p' d' b' e' c') (succ q))))

/-- Short-orbit repetition on `frobOrbitVec`: when `e · p^d ≡ e (mod M)`,
`F_b(e)` of length `d * q` equals `q` times `F_b(e)` of length `d`. -/
theorem frobOrbitVec_periodic {M p d q b e : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hper : Γ ⊢[PRAAx] rem (e * pw p d) M ≐ rem e M) :
    Γ ⊢[PRAAx] frobOrbitVec M p (d * q) b e ≐
      rationalScale M (natCode q) (frobOrbitVec M p d b e) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hper] using [subst_frobOrbitVec, subst_rationalScale, subst_natCode]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  have h1 := frobOrbitVec_at (S M) (S p) (S d * S q) (S b) (S e) c hc
  have h2 := frobHitCount_periodic (b := S b) (c := c) (q := S q) hM hper
  have h3 := (rational_scale_at (S M) (natCode (S q)) (frobOrbitVec (S M) (S p) (S d) (S b) (S e)) c hc).eqTrans
    (multiply_congr (.eqRefl _) (frobOrbitVec_at (S M) (S p) (S d) (S b) (S e) c hc))
  exact h1.eqTrans ((natCode_congr h2).eqTrans
    ((RationalSignedInteger.natCode_multiply (S q) _).eqSymm.eqTrans h3.eqSymm))

/-- Unit-dilation equivariance of `frobHitCount`. -/
theorem frobHitCount_unit_mul {M p m u b e c : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] frobHitCount M p m (u * b) e (rem (u * c) M) ≐
      frobHitCount M p m b e c := by
  have hMp := pos_of_one_le hM
  unfold frobHitCount
  refine sum_congr_bounded frobHitBody frobHitBody _ _ m ?_
  ipra_enter [hi] with [hM, hMp, hu, hc]
    using [subst_inst2, subst_pairT, subst_rem, subst_pw_local, Gcd.subst_gcd]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 1) := var 0
  let Δ := lt i (S m) :: List.map Fm.shift Γ
  have hre : Δ ⊢[PRAAx] S u * S b * S e * pw (S p) i ≐ S u * (S b * S e * pw (S p) i) := by
    ipra_ring
  have hL : Δ ⊢[PRAAx]
      inst2 frobHitBody i (pairT (pairT (S M) (S p)) (pairT (pairT (S u * S b) (S e)) (rem (S u * S c) (S M)))) ≐
      eqb (rem (S u * (S b * S e * pw (S p) i)) (S M)) (rem (S u * S c) (S M)) :=
    (frobHitBody_at (S M) (S p) (S u * S b) (S e) (rem (S u * S c) (S M)) i).eqTrans
      (Common.congrEqb (congrAp2 remF hre (.eqRefl _)) (.eqRefl _))
  have hu' : Δ ⊢[PRAAx] gcd (S u) (S M) ≐ one := by
    simpa only [subst_vec2] using hu
  have hcancel : Δ ⊢[PRAAx]
      eqb (rem (S u * (S b * S e * pw (S p) i)) (S M)) (rem (S u * S c) (S M)) ≐
      eqb (rem (S b * S e * pw (S p) i) (S M)) (S c) := by
    have h1 := rem_mul_unit_eq_eqb (x := S b * S e * pw (S p) i) (y := S c) hM hu'
    have h2 : Δ ⊢[PRAAx] eqb (rem (S b * S e * pw (S p) i) (S M)) (rem (S c) (S M)) ≐
        eqb (rem (S b * S e * pw (S p) i) (S M)) (S c) :=
      Common.congrEqb (.eqRefl _) (Division.div_mod_of_lt hMp hc).andE₂
    exact h1.eqTrans h2
  exact hL.eqTrans (hcancel.eqTrans
    (frobHitBody_at (S M) (S p) (S b) (S e) (S c) i).eqSymm)

/-- Every unit exponent `b` modulo `L = p^m - 1` has a full Frobenius orbit of length `m`
whenever `p ≥ 2`, `m ≥ 1`, and `L ≥ 2`. -/
theorem unit_full_frob_orbit {p m b : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hL : Γ ⊢[PRAAx] le two (monus (pw p m) one))
    (hb : Γ ⊢[PRAAx] gcd b (monus (pw p m) one) ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (var 0 ≐ zero) ⟶
      neg (rem (Syn.shift b) (Syn.shift (monus (pw p m) one)) ≐
        rem (Syn.shift b * pw (Syn.shift p) (var 0)) (Syn.shift (monus (pw p m) one)))) := by
  let L := monus (pw p m) one
  have hmp := pos_of_one_le hm
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans Common.one_le_two hL
  have hLp : Γ ⊢[PRAAx] L ≐ succ (pred L) := OrderPower.N_ge_one hp hmp
  have hgp : Γ ⊢[PRAAx] gcd p L ≐ one := OrderPower.gcd_A_N hp hmp
  have hord : Γ ⊢[PRAAx] Order.ord p L ≐ m := OrderPower.ord_eq hp hmp
  ipra_enter [hh] with [hp, hm, hmp, hL, hL1, hLp, hb, hgp, hord]
    using [subst_rem, subst_pw_local, Gcd.subst_gcd]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let h : PTm (n + 1) := var 0
  let L' := monus (pw (S p) (S m)) one
  have hSL : S L = L' := by
    simp [S, L, L', PTm.subst_monus]
  let Δ := lt h (S m) :: List.map Fm.shift Γ
  refine .impI (.impI ?_)
  let Δ2 := (rem (S b) L' ≐ rem (S b * pw (S p) h) L') :: neg (h ≐ zero) :: Δ
  have hL1' : Δ ⊢[PRAAx] le one L' := by rw [← hSL]; exact hL1
  have hLp' : Δ ⊢[PRAAx] L' ≐ succ (pred L') := by rw [← hSL]; exact hLp
  have hord' : Δ ⊢[PRAAx] Order.ord (S p) L' ≐ S m := by rw [← hSL]; exact hord
  have hone_rem : Δ2 ⊢[PRAAx] rem (S b * one) L' ≐ rem (S b * pw (S p) h) L' :=
    (congrAp2 remF (Common.mul_one_right (S b)) (.eqRefl _)).eqTrans Prf.hyp0
  have hb' : Δ ⊢[PRAAx] gcd (S b) L' ≐ one := by
    simpa only [subst_vec2, L, L', S, PTm.subst_monus, subst_pw_local, subst_one_local] using hb
  have hgp' : Δ ⊢[PRAAx] gcd (S p) L' ≐ one := by
    simpa only [subst_vec2, L, L', S, PTm.subst_monus, subst_pw_local, subst_one_local] using hgp
  have hpw1 : Δ2 ⊢[PRAAx] rem (pw (S p) h) L' ≐ rem one L' :=
    (rem_mul_unit_cancel hL1'.wk.wk hb'.wk.wk hone_rem).eqSymm
  have hdvd : Δ2 ⊢[PRAAx] dvd (S m) h :=
    dvd_congr_left hord'.wk.wk (Order.order_dvd_of_pow hgp'.wk.wk hLp'.wk.wk hpw1)
  have hle : Δ2 ⊢[PRAAx] le (S m) h := by
    refine .orE (zero_or_succ h) ?_ ?_
    · exact .botE _ (Prf.hyp1.wk.impE Prf.hyp0)
    · exact le_congr hmp.wk.wk.wk.eqSymm (.eqRefl h)
        (dvd_le (dvd_congr_left hmp.wk.wk.wk hdvd.wk) Prf.hyp0)
  exact lt_irrefl h .bot (le_trans hh.wk.wk hle)

/-- For unit exponents `b, b'` modulo `L = p^m - 1`, if `b ≡ b' · p^{h₀} (mod L)` for
some `h₀ < m`, then `E_{L*K} * embedVector L K (frobPairingAvg L p m b b') ≐ E_{L*K}`. -/
theorem unit_frobPairingAvg_mul_projector_same_orbit {p m K b b' h₀ : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le two (monus (pw p m) one))
    (hb : Γ ⊢[PRAAx] gcd b (monus (pw p m) one) ≐ one)
    (hh₀ : Γ ⊢[PRAAx] lt h₀ m)
    (hmatch : Γ ⊢[PRAAx] rem b (monus (pw p m) one) ≐ rem (b' * pw p h₀) (monus (pw p m) one)) :
    let L := monus (pw p m) one
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (frobPairingAvg L p m b b')) ≐
      rationalProjector (L * K) := by
  let L := monus (pw p m) one
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans Common.one_le_two hL
  have hpL : Γ ⊢[PRAAx] rem (pw p m) L ≐ one :=
    (OrderPower.cong_m hp (pos_of_one_le hm)).eqTrans (OrderPower.rem_one_small hL)
  exact frobPairingAvg_mul_projector_same_orbit hL1 hK hm hpL
    (frobMatchCount_eq_one_of_full_orbit hL1 hm hpL hh₀ hmatch
      (unit_full_frob_orbit hp hm hL hb))

/-! ## Section C — General masked Frobenius packets and primitive (unit-mask) packet norm -/

private def frobPacketHitBody (W : PTm 2) : PTm 2 :=
  let r := var 1
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let m := fstT (sndT r)
  let x := fstT (sndT (sndT r))
  let e := fstT (sndT (sndT (sndT r)))
  let c := sndT (sndT (sndT (sndT r)))
  inst2 W (var 0) x * frobHitCount M p m (var 0) e c

/-- Weighted Frobenius-orbit hit count `∑_{b < M} W(b, x) · frobHitCount M p m b e c`. -/
def frobPacketHit (W : PTm 2) (M p m x e c : PTm n) : PTm n :=
  ap2 (sumF (frobPacketHitBody W)) M (pairT (pairT M p) (pairT m (pairT x (pairT e c))))

ipra_subst frobPacketHit [subst_sumF_app, subst_pairT]

private theorem frobPacketHitBody_at (W : PTm 2) (M p m x e c b : PTm n) :
    Γ ⊢[PRAAx] inst2 (frobPacketHitBody W) b (pairT (pairT M p) (pairT m (pairT x (pairT e c)))) ≐
      inst2 W b x * frobHitCount M p m b e c := by
  let pl := pairT (pairT M p) (pairT m (pairT x (pairT e c)))
  have hx : Γ ⊢[PRAAx] fstT (sndT (sndT pl)) ≐ x := by ipra_eval [pl, subst_pairT]
  have hfh : Γ ⊢[PRAAx]
      frobHitCount (fstT (fstT pl)) (sndT (fstT pl)) (fstT (sndT pl)) b
        (fstT (sndT (sndT (sndT pl)))) (sndT (sndT (sndT (sndT pl)))) ≐
      frobHitCount M p m b e c := by
    ipra_eval [pl, subst_pairT]
  have heq : inst2 (frobPacketHitBody W) b pl =
      inst2 W b (fstT (sndT (sndT pl))) *
        frobHitCount (fstT (fstT pl)) (sndT (fstT pl)) (fstT (sndT pl)) b
          (fstT (sndT (sndT (sndT pl)))) (sndT (sndT (sndT (sndT pl)))) := by
    simp only [frobPacketHitBody, inst2, PTm.subst_mul, subst_frobHitCount,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Syn.subst_subst]
    congr 1; congr 1; funext i; fin_cases i <;> simp [Syn.subst_var]
  change Γ ⊢[PRAAx] inst2 (frobPacketHitBody W) b pl ≐ _
  rw [heq]
  exact congrMul (congrInst2 W (.eqRefl b) hx) hfh

private def frobPacketVecBody (W : PTm 2) : PTm 2 :=
  let r := var 1
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let m := fstT (sndT r)
  let x := fstT (sndT (sndT r))
  let e := sndT (sndT (sndT r))
  natCode (frobPacketHit W M p m x e (var 0))

/-- Packed cyclic vector `∑_{b < M} W(b, x) · F_b(e)` of width `M`. -/
def frobPacketVec (W : PTm 2) (M p m x e : PTm n) : PTm n :=
  sequence (frobPacketVecBody W) M (pairT (pairT M p) (pairT m (pairT x e)))

ipra_subst frobPacketVec [subst_sequence, subst_pairT]

/-- Coordinate readback of `frobPacketVec`. -/
theorem frobPacketVec_at (W : PTm 2) (M p m x e c : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobPacketVec W M p m x e) c ≐
      natCode (frobPacketHit W M p m x e c) := by
  refine (sequence_decode (frobPacketVecBody W) hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT (pairT M p) (pairT m (pairT x e))] (frobPacketVecBody W) ≐ _
  simp only [frobPacketVecBody, subst_natCode, subst_frobPacketHit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_natCode, subst_frobPacketHit]

private def frobPacketPairInnerB2Body (W₂ : PTm 2) : PTm 2 :=
  let r := var 1
  let b₁ := fstT r
  let w₁ := fstT (sndT r)
  let r2 := sndT (sndT r)
  let M := fstT (fstT r2)
  let p := sndT (fstT r2)
  let m := fstT (sndT r2)
  let x₂ := fstT (sndT (sndT r2))
  let c := sndT (sndT (sndT r2))
  w₁ * inst2 W₂ (var 0) x₂ * frobPairingCount M p m b₁ (var 0) c

private def frobPacketPairOuterBody (W₁ W₂ : PTm 2) : PTm 2 :=
  let k₂ := fstT (var 1)
  let r := sndT (var 1)
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let m := fstT (sndT r)
  let x₁ := fstT (sndT (sndT r))
  let x₂ := fstT (sndT (sndT (sndT r)))
  let c := sndT (sndT (sndT (sndT r)))
  ap2 (sumF (frobPacketPairInnerB2Body W₂)) k₂
    (pairT (var 0) (pairT (inst2 W₁ (var 0) x₁) (pairT (pairT M p) (pairT m (pairT x₂ c)))))

/-- Generalized double pairing count
`∑_{b₁ < k₁} ∑_{b₂ < k₂} W₁(b₁, x₁) · W₂(b₂, x₂) · frobPairingCount M p m b₁ b₂ c`. -/
def frobPacketPairCountGen (W₁ W₂ : PTm 2) (M p m k₁ k₂ x₁ x₂ c : PTm n) : PTm n :=
  ap2 (sumF (frobPacketPairOuterBody W₁ W₂)) k₁
    (pairT k₂ (pairT (pairT M p) (pairT m (pairT x₁ (pairT x₂ c)))))

ipra_subst frobPacketPairCountGen [subst_sumF_app, subst_pairT]

/-- Full double pairing count over `b₁ < M, b₂ < M`. -/
def frobPacketPairCount (W₁ W₂ : PTm 2) (M p m x₁ x₂ c : PTm n) : PTm n :=
  frobPacketPairCountGen W₁ W₂ M p m M M x₁ x₂ c

ipra_subst frobPacketPairCount [subst_frobPacketPairCountGen]

private def frobPacketPairingAvgGenBody (W₁ W₂ : PTm 2) : PTm 2 :=
  let r := var 1
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let m := fstT (sndT r)
  let k₁ := fstT (fstT (sndT (sndT r)))
  let k₂ := sndT (fstT (sndT (sndT r)))
  let x₁ := fstT (sndT (sndT (sndT r)))
  let x₂ := sndT (sndT (sndT (sndT r)))
  normalize (ZT.ofNat (frobPacketPairCountGen W₁ W₂ M p m k₁ k₂ x₁ x₂ (var 0))) (m * M)

/-- Generalized averaged packet pairing vector of width `M`. -/
def frobPacketPairingAvgGen (W₁ W₂ : PTm 2) (M p m k₁ k₂ x₁ x₂ : PTm n) : PTm n :=
  sequence (frobPacketPairingAvgGenBody W₁ W₂) M
    (pairT (pairT M p) (pairT m (pairT (pairT k₁ k₂) (pairT x₁ x₂))))

ipra_subst frobPacketPairingAvgGen [subst_sequence, subst_pairT]

/-- Averaged packet pairing vector over `b₁ < M, b₂ < M`. -/
def frobPacketPairingAvg (W₁ W₂ : PTm 2) (M p m x₁ x₂ : PTm n) : PTm n :=
  frobPacketPairingAvgGen W₁ W₂ M p m M M x₁ x₂

ipra_subst frobPacketPairingAvg [subst_frobPacketPairingAvgGen]

private theorem frobPacketPairingAvgGen_at (W₁ W₂ : PTm 2) (M p m k₁ k₂ x₁ x₂ c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobPacketPairingAvgGen W₁ W₂ M p m k₁ k₂ x₁ x₂) c ≐
      normalize (ZT.ofNat (frobPacketPairCountGen W₁ W₂ M p m k₁ k₂ x₁ x₂ c)) (m * M) := by
  refine (sequence_decode (frobPacketPairingAvgGenBody W₁ W₂) hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT (pairT M p) (pairT m (pairT (pairT k₁ k₂) (pairT x₁ x₂)))]
    (frobPacketPairingAvgGenBody W₁ W₂) ≐ _
  simp only [frobPacketPairingAvgGenBody, subst_normalize, ZT.subst_ofNat,
    subst_frobPacketPairCountGen, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_normalize, ZT.subst_ofNat, subst_frobPacketPairCountGen]

/-- Coordinate readback of `frobPacketPairingAvg`. -/
theorem frobPacketPairingAvg_at (W₁ W₂ : PTm 2) (M p m x₁ x₂ c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobPacketPairingAvg W₁ W₂ M p m x₁ x₂) c ≐
      normalize (ZT.ofNat (frobPacketPairCount W₁ W₂ M p m x₁ x₂ c)) (m * M) :=
  frobPacketPairingAvgGen_at W₁ W₂ M p m M M x₁ x₂ c hc

private def frobPacketGramInnerBody (W₂ : PTm 2) : PTm 2 :=
  let r := var 1
  let b₁ := fstT r
  let w₁ := fstT (sndT r)
  let r2 := sndT (sndT r)
  let M := fstT (fstT r2)
  let p := sndT (fstT r2)
  let m := fstT (sndT r2)
  let x₂ := sndT (sndT r2)
  w₁ * inst2 W₂ (var 0) x₂ * frobMatchCount M p m b₁ (var 0)

private def frobPacketGramOuterBody (W₁ W₂ : PTm 2) : PTm 2 :=
  let k₂ := fstT (var 1)
  let r := sndT (var 1)
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let m := fstT (sndT r)
  let x₁ := fstT (sndT (sndT r))
  let x₂ := sndT (sndT (sndT r))
  ap2 (sumF (frobPacketGramInnerBody W₂)) k₂
    (pairT (var 0) (pairT (inst2 W₁ (var 0) x₁) (pairT (pairT M p) (pairT m x₂))))

/-- Generalized Gram count
`∑_{b₁ < k₁} ∑_{b₂ < k₂} W₁(b₁, x₁) · W₂(b₂, x₂) · frobMatchCount M p m b₁ b₂`. -/
def frobPacketGramCountGen (W₁ W₂ : PTm 2) (M p m k₁ k₂ x₁ x₂ : PTm n) : PTm n :=
  ap2 (sumF (frobPacketGramOuterBody W₁ W₂)) k₁
    (pairT k₂ (pairT (pairT M p) (pairT m (pairT x₁ x₂))))

ipra_subst frobPacketGramCountGen [subst_sumF_app, subst_pairT]

/-- Full Gram count over `b₁ < M, b₂ < M`. -/
def frobPacketGramCount (W₁ W₂ : PTm 2) (M p m x₁ x₂ : PTm n) : PTm n :=
  frobPacketGramCountGen W₁ W₂ M p m M M x₁ x₂

ipra_subst frobPacketGramCount [subst_frobPacketGramCountGen]

/-- Unit-mask body `[gcd(b, M) = 1]` with `var 0 = b` and `var 1 = M`. -/
def unitMaskBody : PTm 2 := unitMask (var 1) (var 0)

private theorem unitMaskBody_at (M b : PTm n) :
    Γ ⊢[PRAAx] inst2 unitMaskBody b M ≐ unitMask M b := by
  ipra_eval [unitMaskBody, subst_unitMask]

/-- If the mask `W` is unit-invariant modulo `M`, then `frobPacketVec W M p m x e`
is unit-invariant modulo `M`. -/
theorem frobPacketVec_unitInvariant (W : PTm 2) (M p m x e : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        gcd (var 0) (Syn.shift (Syn.shift M)) ≐ one ⟶
        inst2 W (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift M)))
          (Syn.shift (Syn.shift x)) ≐
        inst2 W (Syn.shift (var 0)) (Syn.shift (Syn.shift x))))) :
    Γ ⊢[PRAAx] rationalUnitInvariant M (frobPacketVec W M p m x e) := by
  unfold rationalUnitInvariant
  change Γ ⊢[PRAAx] maskUnitInv W M x at hW
  ipra_enter [hc] with [hM, hW]
    using [subst_frobPacketVec, subst_rem, Gcd.subst_gcd, RationalArgmin.subst_rationalEq, subst_maskUnitInv]
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ1 := lt c (S1 M) :: List.map Fm.shift Γ
  ipra_enter [hu, hcop] with [hM, hW, hc]
    using [subst_frobPacketVec, subst_rem, Gcd.subst_gcd, RationalArgmin.subst_rationalEq, subst_maskUnitInv]
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let u : PTm (n + 1 + 1) := var 0
  let M2 := S2 (S1 M); let p2 := S2 (S1 p); let m2 := S2 (S1 m)
  let x2 := S2 (S1 x); let e2 := S2 (S1 e); let c2 := S2 c
  let Δ2 := (gcd u M2 ≐ one) :: lt u M2 :: lt c2 M2 :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hL := frobPacketVec_at W M2 p2 m2 x2 e2 (rem (u * c2) M2)
    (div_mod_at (pos_of_one_le hM)).andE₂
  have hR := frobPacketVec_at W M2 p2 m2 x2 e2 c2 hc
  have hsum : Δ2 ⊢[PRAAx]
      frobPacketHit W M2 p2 m2 x2 e2 (rem (u * c2) M2) ≐
      frobPacketHit W M2 p2 m2 x2 e2 c2 := by
    unfold frobPacketHit
    refine NaturalAffinePermutation.sum_eq_of_affine
      (frobPacketHitBody W) (frobPacketHitBody W) M2 zero u _ _ hM hcop ?_
    ipra_enter [hb] with [hM, hW, hc, hu, hcop]
      using [subst_inst2, subst_pairT, subst_rem, Gcd.subst_gcd, subst_frobHitCount, subst_maskUnitInv]
    let S3 (v : PTm (n + 1 + 1)) := Syn.subst (fun k => var k.succ) v
    let b : PTm (n + 1 + 1 + 1) := var 0
    let Δ3 := lt b (S3 M2) :: List.map Fm.shift Δ2
    have h0 : Δ3 ⊢[PRAAx] rem (zero + S3 u * b) (S3 M2) ≐ rem (S3 u * b) (S3 M2) :=
      congrAp2 remF (zero_add _) (.eqRefl _)
    have hcop' : Δ3 ⊢[PRAAx] gcd (S3 u) (S3 M2) ≐ one := by
      simpa only [subst_vec2, S3, M2, u, S2, S1] using hcop
    have hb3 : Δ3 ⊢[PRAAx] lt b (S3 M2) := hb
    have hW_at : Δ3 ⊢[PRAAx]
        inst2 W (rem (S3 u * b) (S3 M2)) (S3 x2) ≐ inst2 W b (S3 x2) :=
      maskInvariant_at hW hb3 hu hcop'
    have hhit_at : Δ3 ⊢[PRAAx]
        frobHitCount (S3 M2) (S3 p2) (S3 m2) (rem (S3 u * b) (S3 M2)) (S3 e2) (rem (S3 u * S3 c2) (S3 M2)) ≐
        frobHitCount (S3 M2) (S3 p2) (S3 m2) b (S3 e2) (S3 c2) := by
      have h1 := frobHitCount_rem_b (M := S3 M2) (p := S3 p2) (m := S3 m2)
        (b := S3 u * b) (e := S3 e2) (c := rem (S3 u * S3 c2) (S3 M2)) hM
      have h2 : Δ3 ⊢[PRAAx]
          frobHitCount (S3 M2) (S3 p2) (S3 m2) (S3 u * b) (S3 e2) (rem (S3 u * S3 c2) (S3 M2)) ≐
          frobHitCount (S3 M2) (S3 p2) (S3 m2) b (S3 e2) (S3 c2) := by
        unfold frobHitCount
        refine sum_congr_bounded frobHitBody frobHitBody _ _ (S3 m2) ?_
        ipra_enter [hi] with [hM, hc, hcop]
          using [subst_inst2, subst_pairT, subst_rem, subst_pw_local, Gcd.subst_gcd]
        let S4 (v : PTm (n + 1 + 1 + 1)) := Syn.subst (fun k => var k.succ) v
        let i : PTm (n + 1 + 1 + 1 + 1) := var 0
        let Δ4 := lt i (S4 (S3 m2)) :: List.map Fm.shift Δ3
        have hre : Δ4 ⊢[PRAAx]
            S4 (S3 u) * S4 b * S4 (S3 e2) * pw (S4 (S3 p2)) i ≐
            S4 (S3 u) * (S4 b * S4 (S3 e2) * pw (S4 (S3 p2)) i) := by ipra_ring
        have hcop4 : Δ4 ⊢[PRAAx] gcd (S4 (S3 u)) (S4 (S3 M2)) ≐ one := by
          simpa only [subst_vec2_comp, S4, S3, M2, u, S2, S1] using hcop
        have heq1 := rem_mul_unit_eq_eqb (Γ := Δ4) (u := S4 (S3 u))
          (x := S4 b * S4 (S3 e2) * pw (S4 (S3 p2)) i) (y := S4 (S3 c2)) hM hcop4
        have hcm : Δ4 ⊢[PRAAx] rem (S4 (S3 c2)) (S4 (S3 M2)) ≐ S4 (S3 c2) :=
          (Division.div_mod_of_lt (pos_of_one_le hM) hc).andE₂
        exact (frobHitBody_at (S4 (S3 M2)) (S4 (S3 p2)) (S4 (S3 u) * S4 b) (S4 (S3 e2))
            (rem (S4 (S3 u) * S4 (S3 c2)) (S4 (S3 M2))) i).eqTrans
          ((Common.congrEqb (congrAp2 remF hre (.eqRefl _)) (.eqRefl _)).eqTrans
            (heq1.eqTrans ((Common.congrEqb (.eqRefl _) hcm).eqTrans
              (frobHitBody_at (S4 (S3 M2)) (S4 (S3 p2)) (S4 b) (S4 (S3 e2)) (S4 (S3 c2)) i).eqSymm)))
      exact h1.eqTrans h2
    exact (congrInst2 (frobPacketHitBody W) h0 (.eqRefl _)).eqTrans
      ((frobPacketHitBody_at W (S3 M2) (S3 p2) (S3 m2) (S3 x2) (S3 e2)
          (rem (S3 u * S3 c2) (S3 M2)) (rem (S3 u * b) (S3 M2))).eqTrans
        ((congrMul hW_at hhit_at).eqTrans
          (frobPacketHitBody_at W (S3 M2) (S3 p2) (S3 m2) (S3 x2) (S3 e2) (S3 c2) b).eqSymm))
  exact rationalEq_of_eq (hL.eqTrans ((natCode_congr hsum).eqTrans hR.eqSymm))

private def frobPacketRowAvgBody (W₂ : PTm 2) : PTm 2 :=
  let r := var 1
  let M := fstT (fstT r)
  let p := sndT (fstT r)
  let k₂ := fstT (sndT r)
  let b₁ := fstT (fstT (sndT (sndT r)))
  let w₁ := sndT (fstT (sndT (sndT r)))
  let m := fstT (sndT (sndT (sndT r)))
  let x₂ := sndT (sndT (sndT (sndT r)))
  normalize (ZT.ofNat (ap2 (sumF (frobPacketPairInnerB2Body W₂)) k₂
    (pairT b₁ (pairT w₁ (pairT (pairT M p) (pairT m (pairT x₂ (var 0)))))))) (m * M)

private def frobPacketRowAvg (W₂ : PTm 2) (M p m b₁ w₁ k₂ x₂ : PTm n) : PTm n :=
  sequence (frobPacketRowAvgBody W₂) M (pairT (pairT M p) (pairT k₂ (pairT (pairT b₁ w₁) (pairT m x₂))))

ipra_subst frobPacketRowAvg [subst_sequence, subst_pairT]

private theorem frobPacketRowAvg_at (W₂ : PTm 2) (M p m b₁ w₁ k₂ x₂ c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] entry (frobPacketRowAvg W₂ M p m b₁ w₁ k₂ x₂) c ≐
      normalize (ZT.ofNat (ap2 (sumF (frobPacketPairInnerB2Body W₂)) k₂
        (pairT b₁ (pairT w₁ (pairT (pairT M p) (pairT m (pairT x₂ c))))))) (m * M) := by
  refine (sequence_decode (frobPacketRowAvgBody W₂) hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT (pairT M p) (pairT k₂ (pairT (pairT b₁ w₁) (pairT m x₂)))]
    (frobPacketRowAvgBody W₂) ≐ _
  simp only [frobPacketRowAvgBody, subst_normalize, ZT.subst_ofNat, subst_sumF_app,
    subst_pairT, PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_normalize, ZT.subst_ofNat, subst_sumF_app, subst_pairT]

private theorem frobPacketRowAvg_zero (W₂ : PTm 2) (M p m b₁ w₁ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] frobPacketRowAvg W₂ M p m b₁ w₁ zero x₂ ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hm] using [subst_frobPacketRowAvg, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have h0 : Δ ⊢[PRAAx] ap2 (sumF (frobPacketPairInnerB2Body W₂)) zero
      (pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))) ≐ zero :=
    sum_zero _ _
  have hmM : Δ ⊢[PRAAx] le one (S m * S M) := positive_product hm hM
  have hnorm0 : Δ ⊢[PRAAx]
      normalize (ZT.ofNat (ap2 (sumF (frobPacketPairInnerB2Body W₂)) zero
        (pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))))) (S m * S M) ≐
      natCode zero :=
    wellFormed_eq_of_represents hmM (le_refl one)
      (normalize_well_formed _ _ hmM) (normalize_well_formed _ _ (le_refl one))
      (normalize_preserves_value _ _ hmM) (natCode_represents zero)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat]
        rw [natEq h0]
        simp only [Q.mk_zero, map_zero]
        ring)
  exact (frobPacketRowAvg_at W₂ _ _ _ _ _ zero _ c hc).eqTrans
    (hnorm0.eqTrans (rational_zero_at (S M) c hc).eqSymm)

private theorem frobPacketRowAvg_succ (W₂ : PTm 2) (M p m b₁ w₁ k x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] frobPacketRowAvg W₂ M p m b₁ w₁ (succ k) x₂ ≐
      rationalAdd M (frobPacketRowAvg W₂ M p m b₁ w₁ k x₂)
        (rationalScale M (natCode (w₁ * inst2 W₂ k x₂)) (frobPairingAvg M p m b₁ k)) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hm]
    using [subst_frobPacketRowAvg, subst_rationalAdd, subst_rationalScale,
      subst_natCode, subst_inst2, subst_frobPairingAvg]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hmM : Δ ⊢[PRAAx] le one (S m * S M) := positive_product hm hM
  have hL := frobPacketRowAvg_at W₂ (S M) (S p) (S m) (S b₁) (S w₁) (succ (S k)) (S x₂) c hc
  have hbody : Δ ⊢[PRAAx]
      inst2 (frobPacketPairInnerB2Body W₂) (S k)
        (pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))) ≐
      S w₁ * inst2 W₂ (S k) (S x₂) * frobPairingCount (S M) (S p) (S m) (S b₁) (S k) c := by
    let pl := pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))
    have hx : Δ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT pl)))) ≐ S x₂ := by ipra_eval [pl, subst_pairT]
    have hw : Δ ⊢[PRAAx] fstT (sndT pl) ≐ S w₁ := by ipra_eval [pl, subst_pairT]
    have hfp : Δ ⊢[PRAAx]
        frobPairingCount (fstT (fstT (sndT (sndT pl)))) (sndT (fstT (sndT (sndT pl))))
          (fstT (sndT (sndT (sndT pl)))) (fstT pl) (S k) (sndT (sndT (sndT (sndT (sndT pl))))) ≐
        frobPairingCount (S M) (S p) (S m) (S b₁) (S k) c := by
      ipra_eval [pl, subst_pairT]
    have heq : inst2 (frobPacketPairInnerB2Body W₂) (S k) pl =
        fstT (sndT pl) *
          inst2 W₂ (S k) (fstT (sndT (sndT (sndT (sndT pl))))) *
          frobPairingCount (fstT (fstT (sndT (sndT pl)))) (sndT (fstT (sndT (sndT pl))))
            (fstT (sndT (sndT (sndT pl)))) (fstT pl) (S k) (sndT (sndT (sndT (sndT (sndT pl))))) := by
      simp only [frobPacketPairInnerB2Body, inst2, PTm.subst_mul, subst_frobPairingCount,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Syn.subst_subst]
      congr 1; congr 1; congr 1; funext i; fin_cases i <;> simp [Syn.subst_var]
    change Δ ⊢[PRAAx] inst2 (frobPacketPairInnerB2Body W₂) (S k) pl ≐ _
    rw [heq]
    exact congrMul (congrMul hw (congrInst2 W₂ (.eqRefl _) hx)) hfp
  have hstep := (sum_succ' (frobPacketPairInnerB2Body W₂) (S k)
      (pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c)))))).eqTrans
    (congrAdd (.eqRefl _) hbody)
  have hnorm_step : Δ ⊢[PRAAx]
      normalize (ZT.ofNat (ap2 (sumF (frobPacketPairInnerB2Body W₂)) (succ (S k))
        (pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))))) (S m * S M) ≐
      normalize (ZT.ofNat (ap2 (sumF (frobPacketPairInnerB2Body W₂)) (S k)
          (pairT (S b₁) (pairT (S w₁) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))) +
        S w₁ * inst2 W₂ (S k) (S x₂) * frobPairingCount (S M) (S p) (S m) (S b₁) (S k) c)) (S m * S M) :=
    normalize_congr_cross hmM hmM (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat]
      rw [natEq hstep])
  have hterm : Δ ⊢[PRAAx]
      entry (rationalScale (S M) (natCode (S w₁ * inst2 W₂ (S k) (S x₂)))
        (frobPairingAvg (S M) (S p) (S m) (S b₁) (S k))) c ≐
      normalize (ZT.ofNat (S w₁ * inst2 W₂ (S k) (S x₂) *
        frobPairingCount (S M) (S p) (S m) (S b₁) (S k) c)) (S m * S M) :=
    (rational_scale_at (S M) _ _ c hc).eqTrans
      ((multiply_congr (.eqRefl _) (frobPairingAvg_at (S M) (S p) (S m) (S b₁) (S k) c hc)).eqTrans
        (multiply_natCode_normalize _ _ (S m * S M) hmM))
  have hR := (rational_add_at (S M) _ _ c hc).eqTrans
    (add_congr (frobPacketRowAvg_at W₂ (S M) (S p) (S m) (S b₁) (S w₁) (S k) (S x₂) c hc) hterm)
  exact hL.eqTrans (hnorm_step.eqTrans ((normalize_add_nat _ _ (S m * S M) hmM).eqSymm.eqTrans hR.eqSymm))

private theorem frobPacketRowAvg_mul_projector (W₂ : PTm 2) (M K p m b₁ w₁ k₂ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPacketRowAvg W₂ M p m b₁ w₁ k₂ x₂)) ≐
      rationalScale (M * K)
        (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) k₂
          (pairT b₁ (pairT w₁ (pairT (pairT M p) (pairT m x₂))))))
        (rationalProjector (M * K)) := by
  ipra_induct k₂ using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
    subst_embedVector, subst_frobPacketRowAvg, subst_rationalScale, subst_natCode,
    subst_sumF_app, subst_pairT]
  · have h1 : Γ ⊢[PRAAx] embedVector M K (frobPacketRowAvg W₂ M p m b₁ w₁ zero x₂) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx] embedVector M K (frobPacketRowAvg W₂ M p m b₁ w₁ zero x₂) ≐
          embedVector M K (rationalZero M) := by
        ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl K, frobPacketRowAvg_zero W₂ M p m b₁ w₁ x₂ hM hm]
          using [subst_embedVector]
      exact hc.eqTrans (embedVector_zero M K)
    have hL : Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPacketRowAvg W₂ M p m b₁ w₁ zero x₂)) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx]
          rationalProduct (cyclicTensor (M * K)) (M * K)
            (rationalProjector (M * K)) (embedVector M K (frobPacketRowAvg W₂ M p m b₁ w₁ zero x₂)) ≐
          rationalProduct (cyclicTensor (M * K)) (M * K)
            (rationalProjector (M * K)) (rationalZero (M * K)) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl (M * K), .eqRefl _, h1] using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (rational_product_zero_right (cyclicTensor (M * K)) (M * K) _)
    have h0 : Γ ⊢[PRAAx] ap2 (sumF (frobPacketGramInnerBody W₂)) zero
        (pairT b₁ (pairT w₁ (pairT (pairT M p) (pairT m x₂)))) ≐ zero := sum_zero _ _
    have hR : Γ ⊢[PRAAx]
        rationalScale (M * K) (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) zero
          (pairT b₁ (pairT w₁ (pairT (pairT M p) (pairT m x₂)))))) (rationalProjector (M * K)) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx]
          rationalScale (M * K) (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) zero
            (pairT b₁ (pairT w₁ (pairT (pairT M p) (pairT m x₂)))))) (rationalProjector (M * K)) ≐
          rationalScale (M * K) (natCode zero) (rationalProjector (M * K)) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl (M * K), h0, .eqRefl _] using [subst_rationalScale, subst_natCode]
      exact hc.eqTrans (rationalScale_zero_vec (M * K) _)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hM, hK, hm, hpM]
      using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
        subst_embedVector, subst_frobPacketRowAvg, subst_rationalScale, subst_natCode,
        subst_sumF_app, subst_pairT]
    ipra_scope k sh Δ shifting [M]
    let K' := sh K; let p' := sh p; let m' := sh m
    let b1 := sh b₁; let w1 := sh w₁; let x2 := sh x₂
    let MK := M' * K'
    let wk := w1 * inst2 W₂ k x2
    have hemb : Δ ⊢[PRAAx]
        embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 (succ k) x2) ≐
        rationalAdd MK
          (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 k x2))
          (rationalScale MK (natCode wk) (embedVector M' K' (frobPairingAvg M' p' m' b1 k))) := by
      have hc : Δ ⊢[PRAAx]
          embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 (succ k) x2) ≐
          embedVector M' K' (rationalAdd M' (frobPacketRowAvg W₂ M' p' m' b1 w1 k x2)
            (rationalScale M' (natCode wk) (frobPairingAvg M' p' m' b1 k))) := by
        ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M', .eqRefl K', frobPacketRowAvg_succ W₂ M' p' m' b1 w1 k x2 hM hm]
          using [subst_embedVector]
      refine hc.eqTrans ((embedVector_add M' K' _ _ hK).eqTrans ?_)
      ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl MK, .eqRefl _, embedVector_scale M' K' (natCode wk) _ hK]
        using [subst_rationalAdd]
    have hterm : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
          (rationalScale MK (natCode wk) (embedVector M' K' (frobPairingAvg M' p' m' b1 k))) ≐
        rationalScale MK (natCode (wk * frobMatchCount M' p' m' b1 k)) (rationalProjector MK) := by
      refine (cyclic_product_scale_right MK (natCode wk) (rationalProjector MK) _).eqTrans ?_
      have hsub : Δ ⊢[PRAAx]
          rationalScale MK (natCode wk)
            (rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
              (embedVector M' K' (frobPairingAvg M' p' m' b1 k))) ≐
          rationalScale MK (natCode wk)
            (rationalScale MK (natCode (frobMatchCount M' p' m' b1 k)) (rationalProjector MK)) := by
        ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl MK, .eqRefl _, frobPairingAvg_mul_projector (M := M') (K := K') (p := p') (m := m') (b := b1) (b' := k) hM hK hm hpM]
          using [subst_rationalScale]
      exact hsub.eqTrans (rationalScale_mul_scale MK wk (frobMatchCount M' p' m' b1 k) _)
    have hih' : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
          (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 k x2)) ≐
        rationalScale MK (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) k
          (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))))) (rationalProjector MK) := ih
    have hL : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
          (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 (succ k) x2)) ≐
        rationalAdd MK
          (rationalScale MK (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) k
            (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))))) (rationalProjector MK))
          (rationalScale MK (natCode (wk * frobMatchCount M' p' m' b1 k)) (rationalProjector MK)) := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 (succ k) x2)) ≐
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (rationalAdd MK
              (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' b1 w1 k x2))
              (rationalScale MK (natCode wk) (embedVector M' K' (frobPairingAvg M' p' m' b1 k)))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl MK, .eqRefl _, hemb] using [subst_rationalProduct, subst_cyclicTensor]
      refine hc.eqTrans ((rational_product_add_right (cyclicTensor MK) MK _ _ _).eqTrans ?_)
      ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl MK, hih', hterm] using [subst_rationalAdd]
    have hbody : Δ ⊢[PRAAx]
        inst2 (frobPacketGramInnerBody W₂) k
          (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))) ≐
        wk * frobMatchCount M' p' m' b1 k := by
      let pl := pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))
      have hw : Δ ⊢[PRAAx] fstT (sndT pl) ≐ w1 := by ipra_eval [pl, subst_pairT]
      have hx : Δ ⊢[PRAAx] sndT (sndT (sndT (sndT pl))) ≐ x2 := by ipra_eval [pl, subst_pairT]
      have hfm : Δ ⊢[PRAAx]
          frobMatchCount (fstT (fstT (sndT (sndT pl)))) (sndT (fstT (sndT (sndT pl))))
            (fstT (sndT (sndT (sndT pl)))) (fstT pl) k ≐
          frobMatchCount M' p' m' b1 k := by
        ipra_eval [pl, subst_pairT]
      have heq : inst2 (frobPacketGramInnerBody W₂) k pl =
          fstT (sndT pl) * inst2 W₂ k (sndT (sndT (sndT (sndT pl)))) *
            frobMatchCount (fstT (fstT (sndT (sndT pl)))) (sndT (fstT (sndT (sndT pl))))
              (fstT (sndT (sndT (sndT pl)))) (fstT pl) k := by
        simp only [frobPacketGramInnerBody, inst2, PTm.subst_mul, subst_frobMatchCount,
          subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Syn.subst_subst]
        congr 1; congr 1; congr 1; funext i; fin_cases i <;> simp [Syn.subst_var]
      change Δ ⊢[PRAAx] inst2 (frobPacketGramInnerBody W₂) k pl ≐ _
      rw [heq]
      exact congrMul (congrMul hw (congrInst2 W₂ (.eqRefl _) hx)) hfm
    have hstep : Δ ⊢[PRAAx]
        ap2 (sumF (frobPacketGramInnerBody W₂)) (succ k)
          (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))) ≐
        ap2 (sumF (frobPacketGramInnerBody W₂)) k
          (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))) +
          wk * frobMatchCount M' p' m' b1 k :=
      (sum_succ' (frobPacketGramInnerBody W₂) k _).eqTrans (congrAdd (.eqRefl _) hbody)
    have hsc : Δ ⊢[PRAAx]
        rationalScale MK
          (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) k
              (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))) +
            wk * frobMatchCount M' p' m' b1 k)) (rationalProjector MK) ≐
        rationalScale MK
          (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) (succ k)
            (pairT b1 (pairT w1 (pairT (pairT M' p') (pairT m' x2)))))) (rationalProjector MK) := by
      ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
        with [.eqRefl MK, hstep.eqSymm, .eqRefl _] using [subst_rationalScale, subst_natCode]
    exact hL.eqTrans ((rationalAdd_scale_mul MK _ _ _).eqTrans hsc)

private theorem frobPacketPairingAvgGen_zero (W₁ W₂ : PTm 2) (M p m k₂ x₁ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] frobPacketPairingAvgGen W₁ W₂ M p m zero k₂ x₁ x₂ ≐ rationalZero M := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hm] using [subst_frobPacketPairingAvgGen, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have h0 : Δ ⊢[PRAAx] frobPacketPairCountGen W₁ W₂ (S M) (S p) (S m) zero (S k₂) (S x₁) (S x₂) c ≐ zero :=
    sum_zero _ _
  have hmM : Δ ⊢[PRAAx] le one (S m * S M) := positive_product hm hM
  have hnorm0 : Δ ⊢[PRAAx]
      normalize (ZT.ofNat (frobPacketPairCountGen W₁ W₂ (S M) (S p) (S m) zero (S k₂) (S x₁) (S x₂) c)) (S m * S M) ≐
      natCode zero :=
    wellFormed_eq_of_represents hmM (le_refl one)
      (normalize_well_formed _ _ hmM) (normalize_well_formed _ _ (le_refl one))
      (normalize_preserves_value _ _ hmM) (natCode_represents zero)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat]
        rw [natEq h0]
        simp only [Q.mk_zero, map_zero]
        ring)
  exact (frobPacketPairingAvgGen_at W₁ W₂ _ _ _ zero _ _ _ c hc).eqTrans
    (hnorm0.eqTrans (rational_zero_at (S M) c hc).eqSymm)

private theorem frobPacketPairingAvgGen_succ (W₁ W₂ : PTm 2) (M p m k k₂ x₁ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] frobPacketPairingAvgGen W₁ W₂ M p m (succ k) k₂ x₁ x₂ ≐
      rationalAdd M (frobPacketPairingAvgGen W₁ W₂ M p m k k₂ x₁ x₂)
        (frobPacketRowAvg W₂ M p m k (inst2 W₁ k x₁) k₂ x₂) := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hm]
    using [subst_frobPacketPairingAvgGen, subst_rationalAdd, subst_frobPacketRowAvg, subst_inst2]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hmM : Δ ⊢[PRAAx] le one (S m * S M) := positive_product hm hM
  have hL := frobPacketPairingAvgGen_at W₁ W₂ (S M) (S p) (S m) (succ (S k)) (S k₂) (S x₁) (S x₂) c hc
  have hbody : Δ ⊢[PRAAx]
      inst2 (frobPacketPairOuterBody W₁ W₂) (S k)
        (pairT (S k₂) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₁) (pairT (S x₂) c))))) ≐
      ap2 (sumF (frobPacketPairInnerB2Body W₂)) (S k₂)
        (pairT (S k) (pairT (inst2 W₁ (S k) (S x₁)) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))) := by
    let pl := pairT (S k₂) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₁) (pairT (S x₂) c))))
    have hk2 : Δ ⊢[PRAAx] fstT pl ≐ S k₂ := by ipra_eval [pl, subst_pairT]
    have hx1 : Δ ⊢[PRAAx] fstT (sndT (sndT (sndT pl))) ≐ S x₁ := by ipra_eval [pl, subst_pairT]
    have hr : Δ ⊢[PRAAx]
        pairT (pairT (fstT (fstT (sndT pl))) (sndT (fstT (sndT pl))))
          (pairT (fstT (sndT (sndT pl)))
            (pairT (fstT (sndT (sndT (sndT (sndT pl))))) (sndT (sndT (sndT (sndT (sndT pl))))))) ≐
        pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c)) := by
      ipra_eval [pl, subst_pairT]
    have heq : inst2 (frobPacketPairOuterBody W₁ W₂) (S k) pl =
        ap2 (sumF (frobPacketPairInnerB2Body W₂)) (fstT pl)
          (pairT (S k) (pairT (inst2 W₁ (S k) (fstT (sndT (sndT (sndT pl)))))
            (pairT (pairT (fstT (fstT (sndT pl))) (sndT (fstT (sndT pl))))
              (pairT (fstT (sndT (sndT pl)))
                (pairT (fstT (sndT (sndT (sndT (sndT pl))))) (sndT (sndT (sndT (sndT (sndT pl)))))))))) := by
      simp only [frobPacketPairOuterBody, inst2, subst_sumF_app, subst_pairT,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Syn.subst_subst]
      congr 1; congr 1; congr 1; congr 1; funext i; fin_cases i <;> simp [Syn.subst_var]
    change Δ ⊢[PRAAx] inst2 (frobPacketPairOuterBody W₁ W₂) (S k) pl ≐ _
    rw [heq]
    exact congrAp2 (sumF (frobPacketPairInnerB2Body W₂)) hk2
      (congrPairT (.eqRefl (S k)) (congrPairT (congrInst2 W₁ (.eqRefl (S k)) hx1) hr))
  have hstep : Δ ⊢[PRAAx]
      frobPacketPairCountGen W₁ W₂ (S M) (S p) (S m) (succ (S k)) (S k₂) (S x₁) (S x₂) c ≐
      frobPacketPairCountGen W₁ W₂ (S M) (S p) (S m) (S k) (S k₂) (S x₁) (S x₂) c +
        ap2 (sumF (frobPacketPairInnerB2Body W₂)) (S k₂)
          (pairT (S k) (pairT (inst2 W₁ (S k) (S x₁)) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))) :=
    (sum_succ' (frobPacketPairOuterBody W₁ W₂) (S k)
      (pairT (S k₂) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₁) (pairT (S x₂) c)))))).eqTrans
      (congrAdd (.eqRefl _) hbody)
  have hnorm_step : Δ ⊢[PRAAx]
      normalize (ZT.ofNat (frobPacketPairCountGen W₁ W₂ (S M) (S p) (S m) (succ (S k)) (S k₂) (S x₁) (S x₂) c)) (S m * S M) ≐
      normalize (ZT.ofNat (frobPacketPairCountGen W₁ W₂ (S M) (S p) (S m) (S k) (S k₂) (S x₁) (S x₂) c +
        ap2 (sumF (frobPacketPairInnerB2Body W₂)) (S k₂)
          (pairT (S k) (pairT (inst2 W₁ (S k) (S x₁)) (pairT (pairT (S M) (S p)) (pairT (S m) (pairT (S x₂) c))))))) (S m * S M) :=
    normalize_congr_cross hmM hmM (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_ofNat]
      rw [natEq hstep])
  have hR := (rational_add_at (S M) _ _ c hc).eqTrans
    (add_congr (frobPacketPairingAvgGen_at W₁ W₂ (S M) (S p) (S m) (S k) (S k₂) (S x₁) (S x₂) c hc)
      (frobPacketRowAvg_at W₂ (S M) (S p) (S m) (S k) (inst2 W₁ (S k) (S x₁)) (S k₂) (S x₂) c hc))
  exact hL.eqTrans (hnorm_step.eqTrans ((normalize_add_nat _ _ (S m * S M) hmM).eqSymm.eqTrans hR.eqSymm))

private theorem frobPacketPairingAvgGen_mul_projector (W₁ W₂ : PTm 2)
    (M K p m k₁ k₂ x₁ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPacketPairingAvgGen W₁ W₂ M p m k₁ k₂ x₁ x₂)) ≐
      rationalScale (M * K) (natCode (frobPacketGramCountGen W₁ W₂ M p m k₁ k₂ x₁ x₂))
        (rationalProjector (M * K)) := by
  ipra_induct k₁ using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
    subst_embedVector, subst_frobPacketPairingAvgGen, subst_rationalScale, subst_natCode,
    subst_frobPacketGramCountGen]
  · have h1 : Γ ⊢[PRAAx] embedVector M K (frobPacketPairingAvgGen W₁ W₂ M p m zero k₂ x₁ x₂) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx] embedVector M K (frobPacketPairingAvgGen W₁ W₂ M p m zero k₂ x₁ x₂) ≐
          embedVector M K (rationalZero M) := by
        ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M, .eqRefl K, frobPacketPairingAvgGen_zero W₁ W₂ M p m k₂ x₁ x₂ hM hm]
          using [subst_embedVector]
      exact hc.eqTrans (embedVector_zero M K)
    have hL : Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPacketPairingAvgGen W₁ W₂ M p m zero k₂ x₁ x₂)) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx]
          rationalProduct (cyclicTensor (M * K)) (M * K)
            (rationalProjector (M * K)) (embedVector M K (frobPacketPairingAvgGen W₁ W₂ M p m zero k₂ x₁ x₂)) ≐
          rationalProduct (cyclicTensor (M * K)) (M * K)
            (rationalProjector (M * K)) (rationalZero (M * K)) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl (M * K), .eqRefl _, h1] using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (rational_product_zero_right (cyclicTensor (M * K)) (M * K) _)
    have h0 : Γ ⊢[PRAAx] frobPacketGramCountGen W₁ W₂ M p m zero k₂ x₁ x₂ ≐ zero := sum_zero _ _
    have hR : Γ ⊢[PRAAx]
        rationalScale (M * K) (natCode (frobPacketGramCountGen W₁ W₂ M p m zero k₂ x₁ x₂))
          (rationalProjector (M * K)) ≐
        rationalZero (M * K) := by
      have hc : Γ ⊢[PRAAx]
          rationalScale (M * K) (natCode (frobPacketGramCountGen W₁ W₂ M p m zero k₂ x₁ x₂))
            (rationalProjector (M * K)) ≐
          rationalScale (M * K) (natCode zero) (rationalProjector (M * K)) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl (M * K), h0, .eqRefl _] using [subst_rationalScale, subst_natCode]
      exact hc.eqTrans (rationalScale_zero_vec (M * K) _)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih] with [hM, hK, hm, hpM]
      using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
        subst_embedVector, subst_frobPacketPairingAvgGen, subst_rationalScale, subst_natCode,
        subst_frobPacketGramCountGen]
    ipra_scope k sh Δ shifting [M]
    let K' := sh K; let p' := sh p; let m' := sh m
    let k₂' := sh k₂; let x1 := sh x₁; let x2 := sh x₂
    let MK := M' * K'
    have hemb : Δ ⊢[PRAAx]
        embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' (succ k) k₂' x1 x2) ≐
        rationalAdd MK
          (embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' k k₂' x1 x2))
          (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' k (inst2 W₁ k x1) k₂' x2)) := by
      have hc : Δ ⊢[PRAAx]
          embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' (succ k) k₂' x1 x2) ≐
          embedVector M' K' (rationalAdd M'
            (frobPacketPairingAvgGen W₁ W₂ M' p' m' k k₂' x1 x2)
            (frobPacketRowAvg W₂ M' p' m' k (inst2 W₁ k x1) k₂' x2)) := by
        ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl M', .eqRefl K', frobPacketPairingAvgGen_succ W₁ W₂ M' p' m' k k₂' x1 x2 hM hm]
          using [subst_embedVector]
      exact hc.eqTrans (embedVector_add M' K' _ _ hK)
    have hrow := frobPacketRowAvg_mul_projector W₂ M' K' p' m' k (inst2 W₁ k x1) k₂' x2 hM hK hm hpM
    have hih' : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
          (embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' k k₂' x1 x2)) ≐
        rationalScale MK (natCode (frobPacketGramCountGen W₁ W₂ M' p' m' k k₂' x1 x2))
          (rationalProjector MK) := ih
    have hL : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
          (embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' (succ k) k₂' x1 x2)) ≐
        rationalAdd MK
          (rationalScale MK (natCode (frobPacketGramCountGen W₁ W₂ M' p' m' k k₂' x1 x2))
            (rationalProjector MK))
          (rationalScale MK (natCode (ap2 (sumF (frobPacketGramInnerBody W₂)) k₂'
            (pairT k (pairT (inst2 W₁ k x1) (pairT (pairT M' p') (pairT m' x2))))))
            (rationalProjector MK)) := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' (succ k) k₂' x1 x2)) ≐
          rationalProduct (cyclicTensor MK) MK (rationalProjector MK)
            (rationalAdd MK
              (embedVector M' K' (frobPacketPairingAvgGen W₁ W₂ M' p' m' k k₂' x1 x2))
              (embedVector M' K' (frobPacketRowAvg W₂ M' p' m' k (inst2 W₁ k x1) k₂' x2))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl MK, .eqRefl _, hemb] using [subst_rationalProduct, subst_cyclicTensor]
      refine hc.eqTrans ((rational_product_add_right (cyclicTensor MK) MK _ _ _).eqTrans ?_)
      ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl MK, hih', hrow] using [subst_rationalAdd]
    have hbody : Δ ⊢[PRAAx]
        inst2 (frobPacketGramOuterBody W₁ W₂) k
          (pairT k₂' (pairT (pairT M' p') (pairT m' (pairT x1 x2)))) ≐
        ap2 (sumF (frobPacketGramInnerBody W₂)) k₂'
          (pairT k (pairT (inst2 W₁ k x1) (pairT (pairT M' p') (pairT m' x2)))) := by
      let pl := pairT k₂' (pairT (pairT M' p') (pairT m' (pairT x1 x2)))
      have hk2 : Δ ⊢[PRAAx] fstT pl ≐ k₂' := by ipra_eval [pl, subst_pairT]
      have hx1 : Δ ⊢[PRAAx] fstT (sndT (sndT (sndT pl))) ≐ x1 := by ipra_eval [pl, subst_pairT]
      have hr : Δ ⊢[PRAAx]
          pairT (pairT (fstT (fstT (sndT pl))) (sndT (fstT (sndT pl))))
            (pairT (fstT (sndT (sndT pl))) (sndT (sndT (sndT (sndT pl))))) ≐
          pairT (pairT M' p') (pairT m' x2) := by
        ipra_eval [pl, subst_pairT]
      have heq : inst2 (frobPacketGramOuterBody W₁ W₂) k pl =
          ap2 (sumF (frobPacketGramInnerBody W₂)) (fstT pl)
            (pairT k (pairT (inst2 W₁ k (fstT (sndT (sndT (sndT pl)))))
              (pairT (pairT (fstT (fstT (sndT pl))) (sndT (fstT (sndT pl))))
                (pairT (fstT (sndT (sndT pl))) (sndT (sndT (sndT (sndT pl)))))))) := by
        simp only [frobPacketGramOuterBody, inst2, subst_sumF_app, subst_pairT,
          subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Syn.subst_subst]
        congr 1; congr 1; congr 1; congr 1; funext i; fin_cases i <;> simp [Syn.subst_var]
      change Δ ⊢[PRAAx] inst2 (frobPacketGramOuterBody W₁ W₂) k pl ≐ _
      rw [heq]
      exact congrAp2 (sumF (frobPacketGramInnerBody W₂)) hk2
        (congrPairT (.eqRefl k) (congrPairT (congrInst2 W₁ (.eqRefl k) hx1) hr))
    have hstep : Δ ⊢[PRAAx]
        frobPacketGramCountGen W₁ W₂ M' p' m' (succ k) k₂' x1 x2 ≐
        frobPacketGramCountGen W₁ W₂ M' p' m' k k₂' x1 x2 +
          ap2 (sumF (frobPacketGramInnerBody W₂)) k₂'
            (pairT k (pairT (inst2 W₁ k x1) (pairT (pairT M' p') (pairT m' x2)))) :=
      (sum_succ' (frobPacketGramOuterBody W₁ W₂) k _).eqTrans (congrAdd (.eqRefl _) hbody)
    have hsc : Δ ⊢[PRAAx]
        rationalScale MK
          (natCode (frobPacketGramCountGen W₁ W₂ M' p' m' k k₂' x1 x2 +
            ap2 (sumF (frobPacketGramInnerBody W₂)) k₂'
              (pairT k (pairT (inst2 W₁ k x1) (pairT (pairT M' p') (pairT m' x2))))))
          (rationalProjector MK) ≐
        rationalScale MK
          (natCode (frobPacketGramCountGen W₁ W₂ M' p' m' (succ k) k₂' x1 x2))
          (rationalProjector MK) := by
      ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
        with [.eqRefl MK, hstep.eqSymm, .eqRefl _] using [subst_rationalScale, subst_natCode]
    exact hL.eqTrans ((rationalAdd_scale_mul MK _ _ _).eqTrans hsc)

/-- General masked Frobenius packet Gram projection modulo `E_{M*K}`:
`E_{M*K} * embedVector M K (frobPacketPairingAvg W₁ W₂ M p m x₁ x₂) ≐
 frobPacketGramCount W₁ W₂ M p m x₁ x₂ · E_{M*K}`. -/
theorem frobPacketPairingAvg_mul_projector (W₁ W₂ : PTm 2)
    (M K p m x₁ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPacketPairingAvg W₁ W₂ M p m x₁ x₂)) ≐
      rationalScale (M * K) (natCode (frobPacketGramCount W₁ W₂ M p m x₁ x₂))
        (rationalProjector (M * K)) :=
  frobPacketPairingAvgGen_mul_projector W₁ W₂ M K p m M M x₁ x₂ hM hK hm hpM

/-- Disjointness specialization: when `frobPacketGramCount ≐ zero`, the projected packet
pairing vanishes modulo `E_{M*K}`. -/
theorem frobPacketPairingAvg_mul_projector_disjoint (W₁ W₂ : PTm 2)
    (M K p m x₁ x₂ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hK : Γ ⊢[PRAAx] le one K)
    (hm : Γ ⊢[PRAAx] le one m) (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (hzero : Γ ⊢[PRAAx] frobPacketGramCount W₁ W₂ M p m x₁ x₂ ≐ zero) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K)
        (rationalProjector (M * K)) (embedVector M K (frobPacketPairingAvg W₁ W₂ M p m x₁ x₂)) ≐
      rationalZero (M * K) := by
  have h1 := frobPacketPairingAvg_mul_projector W₁ W₂ M K p m x₁ x₂ hM hK hm hpM
  have h2 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode (frobPacketGramCount W₁ W₂ M p m x₁ x₂))
        (rationalProjector (M * K)) ≐
      rationalScale (M * K) (natCode zero) (rationalProjector (M * K)) := by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl (M * K), hzero, .eqRefl _] using [subst_rationalScale, subst_natCode]
  exact h1.eqTrans (h2.eqTrans (rationalScale_zero_vec (M * K) _))

/-- `unitMaskBody` is unit-invariant modulo any `M ≥ 1`. -/
theorem unitMask_unitInvariant (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
        gcd (var 0) (Syn.shift (Syn.shift M)) ≐ one ⟶
        inst2 unitMaskBody (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift M)))
          (Syn.shift (Syn.shift M)) ≐
        inst2 unitMaskBody (Syn.shift (var 0)) (Syn.shift (Syn.shift M)))) := by
  ipra_enter [hb] with [hM] using [subst_inst2, subst_rem, Gcd.subst_gcd]
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let b : PTm (n + 1) := var 0
  let Δ1 := lt b (S1 M) :: List.map Fm.shift Γ
  ipra_enter [hu, hcop] with [hM, hb] using [subst_inst2, subst_rem, Gcd.subst_gcd]
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let u : PTm (n + 1 + 1) := var 0
  let M2 := S2 (S1 M); let b2 := S2 b
  let Δ2 := (gcd u M2 ≐ one) :: lt u M2 :: lt b2 M2 :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hMp : Δ2 ⊢[PRAAx] M2 ≐ succ (pred M2) := pos_of_one_le hM
  have hL := unitMaskBody_at (Γ := Δ2) M2 (rem (u * b2) M2)
  have hR := unitMaskBody_at (Γ := Δ2) M2 b2
  have heq : Δ2 ⊢[PRAAx] unitMask M2 (rem (u * b2) M2) ≐ unitMask M2 b2 := by
    unfold unitMask
    have hgr : Δ2 ⊢[PRAAx] gcd (rem (u * b2) M2) M2 ≐ gcd (u * b2) M2 := Gcd.gcd_rem (u * b2) M2
    refine (Common.congrEqb hgr (.eqRefl one)).eqTrans ?_
    refine .orE (eq_or_ne (gcd b2 M2) one) ?_ ?_
    · have h1 : (gcd b2 M2 ≐ one) :: Δ2 ⊢[PRAAx] gcd (u * b2) M2 ≐ one :=
        coprime_mul_left hcop.wk Prf.hyp0
      exact (eqb_of_eq h1).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
    · have hne0 : (neg (gcd b2 M2 ≐ one)) :: Δ2 ⊢[PRAAx] neg (gcd b2 M2 ≐ one) := Prf.hyp0
      have hne1 : (neg (gcd b2 M2 ≐ one)) :: Δ2 ⊢[PRAAx] neg (gcd (u * b2) M2 ≐ one) :=
        .impI (hne0.wk.impE (Gcd.coprime_divisors Prf.hyp0
          (dvd_of_multiple (mul_comm u b2)) (LeanProofs.IPRA.dvd_refl M2)))
      exact (eqb_of_ne hne1).eqTrans (eqb_of_ne hne0).eqSymm
  exact hL.eqTrans (heq.eqTrans hR.eqSymm)

/-- For a unit `b` modulo `L = p^m - 1`, `∑_{b' < L} unitMask L b' · frobMatchCount L p m b b' ≐ m`. -/
theorem unit_frobMatchSum_eq {p m b : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hL : Γ ⊢[PRAAx] le two (monus (pw p m) one))
    (hb : Γ ⊢[PRAAx] gcd b (monus (pw p m) one) ≐ one) :
    let L := monus (pw p m) one
    Γ ⊢[PRAAx] ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) L
        (pairT b (pairT one (pairT (pairT L p) (pairT m L)))) ≐ m := by
  let L := monus (pw p m) one
  have hmp := pos_of_one_le hm
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans Common.one_le_two hL
  have hLp : Γ ⊢[PRAAx] L ≐ succ (pred L) := OrderPower.N_ge_one hp hmp
  have hgp : Γ ⊢[PRAAx] gcd p L ≐ one := OrderPower.gcd_A_N hp hmp
  let pl := pairT b (pairT (pairT L p) (pairT m L))
  let bodyBH : PTm 3 :=
    let r := var 2
    let b₁ := fstT r
    let r1 := sndT r
    let L₁ := fstT (fstT r1)
    let p₁ := sndT (fstT r1)
    unitMask L₁ (var 0) * eqb (rem b₁ L₁) (rem (var 0 * pw p₁ (var 1)) L₁)
  have hlhs : Γ ⊢[PRAAx]
      ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) L
        (pairT b (pairT one (pairT (pairT L p) (pairT m L)))) ≐
      ap2 (sumF (oB bodyBH)) L (pairT m pl) := by
    refine sum_congr_bounded (frobPacketGramInnerBody unitMaskBody) (oB bodyBH) _ _ L ?_
    ipra_enter [hb'] using [subst_inst2, subst_pairT, subst_unitMask, subst_frobMatchCount]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let b' : PTm (n + 1) := var 0
    let Δ := lt b' (S L) :: List.map Fm.shift Γ
    have h1 : Δ ⊢[PRAAx]
        inst2 (frobPacketGramInnerBody unitMaskBody) b'
          (pairT (S b) (pairT one (pairT (pairT (S L) (S p)) (pairT (S m) (S L))))) ≐
        unitMask (S L) b' * frobMatchCount (S L) (S p) (S m) (S b) b' := by
      ipra_eval [frobPacketGramInnerBody, unitMaskBody, subst_unitMask, subst_frobMatchCount]
      exact congrMul (one_mul _) (.eqRefl _)
    have h2 : Δ ⊢[PRAAx]
        inst2 (oB bodyBH) b' (pairT (S m) (S pl)) ≐
        ap2 (sumF (rowB bodyBH)) (S m) (pairT b' (S pl)) := by
      ipra_eval [oB, subst_sumF_app, subst_pairT]
    have h3 : Δ ⊢[PRAAx]
        ap2 (sumF (rowB bodyBH)) (S m) (pairT b' (S pl)) ≐
        unitMask (S L) b' * frobMatchCount (S L) (S p) (S m) (S b) b' := by
      unfold frobMatchCount
      refine (sum_congr_bounded (rowB bodyBH) (sndT (var 1) * inst2 frobMatchBody (var 0) (fstT (var 1)))
        (pairT b' (S pl)) (pairT (pairT (pairT (S L) (S p)) (pairT (S b) b')) (unitMask (S L) b')) (S m) ?_).eqTrans
        (sum_mul_left_local frobMatchBody (S m) (pairT (pairT (S L) (S p)) (pairT (S b) b')) (unitMask (S L) b'))
      ipra_enter [hh] using [subst_inst2, subst_pairT, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let h : PTm (n + 1 + 1) := var 0
      let Δh := lt h (S2 (S m)) :: List.map Fm.shift Δ
      have hL_ev : Δh ⊢[PRAAx]
          inst2 (rowB bodyBH) h (pairT (S2 b') (S2 (S pl))) ≐
          unitMask (S2 (S L)) (S2 b') *
            eqb (rem (S2 (S b)) (S2 (S L))) (rem (S2 b' * pw (S2 (S p)) h) (S2 (S L))) := by
        simp only [S2, S, pl, subst_pairT, hss]
        ipra_eval [rowB, bodyBH, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
      have hR_ev : Δh ⊢[PRAAx]
          inst2 (sndT (var 1) * inst2 frobMatchBody (var 0) (fstT (var 1))) h
            (pairT (pairT (pairT (S2 (S L)) (S2 (S p))) (pairT (S2 (S b)) (S2 b')))
              (unitMask (S2 (S L)) (S2 b'))) ≐
          unitMask (S2 (S L)) (S2 b') *
            eqb (rem (S2 (S b)) (S2 (S L))) (rem (S2 b' * pw (S2 (S p)) h) (S2 (S L))) := by
        have h1 : Δh ⊢[PRAAx]
            inst2 (sndT (var 1) * inst2 frobMatchBody (var 0) (fstT (var 1))) h
              (pairT (pairT (pairT (S2 (S L)) (S2 (S p))) (pairT (S2 (S b)) (S2 b')))
                (unitMask (S2 (S L)) (S2 b'))) ≐
            unitMask (S2 (S L)) (S2 b') *
              inst2 frobMatchBody h (pairT (pairT (S2 (S L)) (S2 (S p))) (pairT (S2 (S b)) (S2 b'))) := by
          simp only [inst2, PTm.subst_mul, subst_sndT, Syn.subst_subst,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [subst_comp_fst_inst2]
          exact congrMul (snd_pair _ _) (congrInst2 frobMatchBody (.eqRefl h) (fst_pair _ _))
        exact h1.eqTrans (congrMul (.eqRefl _) (frobMatchBody_at _ _ _ _ h))
      exact hL_ev.eqTrans hR_ev.eqSymm
    exact h1.eqTrans (h2.eqTrans h3).eqSymm
  have hswap := fubini (Γ := Γ) bodyBH L m pl
  have hconst : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 (pB bodyBH) (var 0) (Syn.shift (pairT L pl)) ≐ Syn.shift one) := by
    ipra_enter [hh] with [hp, hm, hmp, hL, hL1, hLp, hb, hgp]
      using [subst_inst2, subst_pairT, Gcd.subst_gcd, subst_rem, subst_pw_local]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let h : PTm (n + 1) := var 0
    let Δ := lt h (S m) :: List.map Fm.shift Γ
    have hpa : Δ ⊢[PRAAx] inst2 (pB bodyBH) h (pairT (S L) (S pl)) ≐
        ap2 (sumF (colB bodyBH)) (S L) (pairT h (S pl)) := by
      ipra_eval [pB, subst_sumF_app, subst_pairT]
    let ph := pw (S p) h
    have hgp' : Δ ⊢[PRAAx] gcd (S p) (S L) ≐ one := by
      simpa only [subst_vec2, L, S, PTm.subst_monus, subst_pw_local, subst_one_local] using hgp
    have hb' : Δ ⊢[PRAAx] gcd (S b) (S L) ≐ one := by
      simpa only [subst_vec2, L, S, PTm.subst_monus, subst_pw_local, subst_one_local] using hb
    have hcop_ph : Δ ⊢[PRAAx] gcd ph (S L) ≐ one := coprime_pow_left hgp' h
    let inv_ph := inverseResidue ph (S L)
    have hinv_mul : Δ ⊢[PRAAx] rem (inv_ph * ph) (S L) ≐ rem one (S L) :=
      inverse_residue_mul ph (S L) hLp hcop_ph
    have hcop_inv : Δ ⊢[PRAAx] gcd inv_ph (S L) ≐ one := by
      have h1 : Δ ⊢[PRAAx] gcd (rem (inv_ph * ph) (S L)) (S L) ≐ one :=
        (Gcd.congrGcd hinv_mul (.eqRefl _)).eqTrans
          ((Gcd.gcd_rem one (S L)).eqTrans (gcd_comm_one (pos_of_one_le (le_refl one)) (DiophantineNumberTheory.Coprime.coprime_one (S L))))
      exact Gcd.coprime_divisors ((Gcd.gcd_rem (inv_ph * ph) (S L)).eqSymm.eqTrans h1)
        (dvd_of_multiple (.eqRefl (inv_ph * ph))) (LeanProofs.IPRA.dvd_refl (S L))
    let b₀ := rem (S b * inv_ph) (S L)
    have hb₀_lt : Δ ⊢[PRAAx] lt b₀ (S L) := (div_mod_at hLp).andE₂
    have hb₀_cop : Δ ⊢[PRAAx] gcd b₀ (S L) ≐ one :=
      (Gcd.gcd_rem (S b * inv_ph) (S L)).eqTrans (coprime_mul_left hb' hcop_inv)
    have hb₀_match : Δ ⊢[PRAAx] rem (S b) (S L) ≐ rem (b₀ * ph) (S L) := by
      have h1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hLp
        (x := b₀) (y := S b * inv_ph) (x' := ph) (y' := ph) (rem_idem hLp) (.eqRefl _)
      have h2 : Δ ⊢[PRAAx] rem ((S b * inv_ph) * ph) (S L) ≐ rem (S b * (inv_ph * ph)) (S L) :=
        congrAp2 remF (mul_assoc (S b) inv_ph ph) (.eqRefl _)
      have h3 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hLp
        (x := S b) (y := S b) (x' := inv_ph * ph) (y' := one) (.eqRefl _) hinv_mul
      exact (congrAp2 remF (Common.mul_one_right (S b)).eqSymm (.eqRefl _)).eqTrans
        (h3.eqSymm.eqTrans (h2.eqSymm.eqTrans h1.eqSymm))
    have hsp3 := (congrAp2 (sumF (colB bodyBH)) (split_at_lt hb₀_lt) (.eqRefl _)).eqTrans
      (sum_split₃ (colB bodyBH) b₀ one (monus (S L) (succ b₀)) (pairT h (S pl)))
    have hseg1 : Δ ⊢[PRAAx] ap2 (sumF (colB bodyBH)) b₀ (pairT h (S pl)) ≐ zero := by
      refine sum_zero_of_bounded (colB bodyBH) (pairT h (S pl)) b₀ ?_
      ipra_enter [hb'] with [hL1, hLp, hcop_ph, hb₀_lt, hb₀_match]
        using [subst_inst2, subst_pairT, Gcd.subst_gcd, subst_rem, subst_pw_local]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let b' : PTm (n + 1 + 1) := var 0
      let Δb := lt b' (S2 b₀) :: List.map Fm.shift Δ
      have hblt : Δb ⊢[PRAAx] lt b' (S2 (S L)) := le_trans hb' (le_of_lt hb₀_lt)
      have hne : Δb ⊢[PRAAx] neg (b' ≐ S2 b₀) :=
        .impI (lt_irrefl (S2 b₀) .bot (le_congr (congrSucc Prf.hyp0) (.eqRefl _) hb'.wk))
      have hcol : Δb ⊢[PRAAx] inst2 (colB bodyBH) b' (pairT (S2 h) (S2 (S pl))) ≐
          unitMask (S2 (S L)) b' *
            eqb (rem (S2 (S b)) (S2 (S L))) (rem (b' * S2 ph) (S2 (S L))) := by
        simp only [S2, S, pl, ph, subst_pairT, subst_pw_local, hss]
        ipra_eval [colB, bodyBH, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
      have hz0 : Δb ⊢[PRAAx]
          eqb (rem (S2 (S b)) (S2 (S L))) (rem (b' * S2 ph) (S2 (S L))) ≐ zero :=
        eqb_of_ne (.impI (hne.wk.impE (by
          let Δeq := (rem (S2 (S b)) (S2 (S L)) ≐ rem (b' * S2 ph) (S2 (S L))) :: Δb
          have hcp_b : Δb ⊢[PRAAx] gcd (S2 ph) (S2 (S L)) ≐ one := by
            simpa only [subst_vec2] using hcop_ph
          have h1 : Δeq ⊢[PRAAx] rem b' (S2 (S L)) ≐ rem (S2 b₀) (S2 (S L)) :=
            rem_mul_unit_cancel (Γ := Δeq) (u := S2 ph) hL1.wk hcp_b.wk
              ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
                (Prf.hyp0.eqSymm.eqTrans (hb₀_match.wk.eqTrans (congrAp2 remF (mul_comm _ _) (.eqRefl _)))))
          exact (Division.div_mod_of_lt (pos_of_one_le hL1.wk) hblt.wk).andE₂.eqSymm.eqTrans
            (h1.eqTrans (Division.div_mod_of_lt (pos_of_one_le hL1.wk) hb₀_lt.wk).andE₂))))
      exact hcol.eqTrans ((congrMul (.eqRefl _) hz0).eqTrans (mul_zero _))
    have hseg2 : Δ ⊢[PRAAx]
        ap2 (sumF (offB (colB bodyBH))) one (pairT b₀ (pairT h (S pl))) ≐ one := by
      have h1 := sum_singleton (Γ := Δ) (offB (colB bodyBH)) (pairT b₀ (pairT h (S pl)))
      have hoff : Δ ⊢[PRAAx]
          inst2 (offB (colB bodyBH)) zero (pairT b₀ (pairT h (S pl))) ≐
          unitMask (S L) (b₀ + zero) *
            eqb (rem (S b) (S L)) (rem ((b₀ + zero) * ph) (S L)) := by
        simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
          PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine (congrInst2 (colB bodyBH) (congrAdd (fst_pair _ _) (.eqRefl zero)) (snd_pair _ _)).eqTrans ?_
        simp only [S, pl, ph, subst_pairT]
        ipra_eval [colB, bodyBH, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
      have hmask1 : Δ ⊢[PRAAx] unitMask (S L) (b₀ + zero) ≐ one :=
        eqb_of_eq ((Gcd.congrGcd (add_zero b₀) (.eqRefl _)).eqTrans hb₀_cop)
      have heqb1 : Δ ⊢[PRAAx] eqb (rem (S b) (S L)) (rem ((b₀ + zero) * ph) (S L)) ≐ one :=
        eqb_of_eq (hb₀_match.eqTrans (congrAp2 remF (congrMul (add_zero b₀).eqSymm (.eqRefl _)) (.eqRefl _)))
      exact h1.eqTrans (hoff.eqTrans ((congrMul hmask1 heqb1).eqTrans (one_mul one)))
    have hseg3 : Δ ⊢[PRAAx]
        ap2 (sumF (offB (colB bodyBH))) (monus (S L) (succ b₀)) (pairT (b₀ + one) (pairT h (S pl))) ≐ zero := by
      refine sum_zero_of_bounded (offB (colB bodyBH)) (pairT (b₀ + one) (pairT h (S pl)))
        (monus (S L) (succ b₀)) ?_
      ipra_enter [hj] with [hL1, hLp, hcop_ph, hb₀_lt, hb₀_match]
        using [subst_inst2, subst_pairT, Gcd.subst_gcd, subst_rem, subst_pw_local]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let j : PTm (n + 1 + 1) := var 0
      let Δj := lt j (monus (S2 (S L)) (succ (S2 b₀))) :: List.map Fm.shift Δ
      have hl : Δj ⊢[PRAAx] succ (S2 b₀ + one + j) ≐ succ (S2 b₀) + succ j := by ipra_ring
      have hlt_L : Δj ⊢[PRAAx] lt (S2 b₀ + one + j) (S2 (S L)) :=
        le_congr hl.eqSymm (eq_add_of_le hb₀_lt).eqSymm (add_le_add_left (succ (S2 b₀)) hj)
      have hgt : Δj ⊢[PRAAx] lt (S2 b₀) (S2 b₀ + one + j) := le_of_eq_add (d := j) (by ipra_ring)
      have hne : Δj ⊢[PRAAx] neg (S2 b₀ + one + j ≐ S2 b₀) :=
        .impI (lt_irrefl (S2 b₀) .bot (le_congr (.eqRefl _) Prf.hyp0 hgt.wk))
      have hoff : Δj ⊢[PRAAx]
          inst2 (offB (colB bodyBH)) j (pairT (S2 b₀ + one) (pairT (S2 h) (S2 (S pl)))) ≐
          unitMask (S2 (S L)) (S2 b₀ + one + j) *
            eqb (rem (S2 (S b)) (S2 (S L))) (rem ((S2 b₀ + one + j) * S2 ph) (S2 (S L))) := by
        simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
          PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine (congrInst2 (colB bodyBH) (congrAdd (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)).eqTrans ?_
        simp only [S2, S, pl, ph, subst_pairT, subst_pw_local, hss]
        ipra_eval [colB, bodyBH, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
      have hz0 : Δj ⊢[PRAAx]
          eqb (rem (S2 (S b)) (S2 (S L))) (rem ((S2 b₀ + one + j) * S2 ph) (S2 (S L))) ≐ zero :=
        eqb_of_ne (.impI (hne.wk.impE (by
          let Δeq := (rem (S2 (S b)) (S2 (S L)) ≐ rem ((S2 b₀ + one + j) * S2 ph) (S2 (S L))) :: Δj
          have hcp_j : Δj ⊢[PRAAx] gcd (S2 ph) (S2 (S L)) ≐ one := by
            simpa only [subst_vec2] using hcop_ph
          have h1 : Δeq ⊢[PRAAx] rem (S2 b₀ + one + j) (S2 (S L)) ≐ rem (S2 b₀) (S2 (S L)) :=
            rem_mul_unit_cancel (Γ := Δeq) (u := S2 ph) hL1.wk hcp_j.wk
              ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
                (Prf.hyp0.eqSymm.eqTrans (hb₀_match.wk.eqTrans (congrAp2 remF (mul_comm _ _) (.eqRefl _)))))
          exact (Division.div_mod_of_lt (pos_of_one_le hL1.wk) hlt_L.wk).andE₂.eqSymm.eqTrans
            (h1.eqTrans (Division.div_mod_of_lt (pos_of_one_le hL1.wk) hb₀_lt.wk).andE₂))))
      exact hoff.eqTrans ((congrMul (.eqRefl _) hz0).eqTrans (mul_zero _))
    exact hpa.eqTrans (hsp3.eqTrans ((congrAdd (congrAdd hseg1 hseg2) hseg3).eqTrans
      ((congrAdd (zero_add one) (.eqRefl zero)).eqTrans (add_zero one))))
  exact hlhs.eqTrans (hswap.eqTrans
    ((SumTactics.sum_const_of (pB bodyBH) m one (pairT L pl) hconst).eqTrans (Common.mul_one_right m)))

/-- Primitive (unit-mask) packet Gram count:
`frobPacketGramCount unitMaskBody unitMaskBody L p m L L ≐ m * φ(L)` for `L = p^m - 1`. -/
theorem unit_frobPacketGramCount_eq {p m : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hL : Γ ⊢[PRAAx] le two (monus (pw p m) one)) :
    let L := monus (pw p m) one
    Γ ⊢[PRAAx] frobPacketGramCount unitMaskBody unitMaskBody L p m L L ≐ m * phi L := by
  let L := monus (pw p m) one
  let totMulBody : PTm 2 := inst2 totBody (var 0) (fstT (var 1)) * sndT (var 1)
  have hcongr : Γ ⊢[PRAAx]
      frobPacketGramCount unitMaskBody unitMaskBody L p m L L ≐
      ap2 (sumF totBody) L L * m := by
    refine (sum_congr_bounded (frobPacketGramOuterBody unitMaskBody unitMaskBody) totMulBody _ (pairT L m) L ?_).eqTrans
      (sum_mul_right_local totBody L L m)
    ipra_enter [hb₁] with [hp, hm, hL]
      using [subst_inst2, subst_pairT, Gcd.subst_gcd, subst_rem, subst_pw_local]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let b₁ : PTm (n + 1) := var 0
    let Δ := lt b₁ (S L) :: List.map Fm.shift Γ
    have h1 : Δ ⊢[PRAAx]
        inst2 (frobPacketGramOuterBody unitMaskBody unitMaskBody) b₁
          (pairT (S L) (pairT (pairT (S L) (S p)) (pairT (S m) (pairT (S L) (S L))))) ≐
        ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) (S L)
          (pairT b₁ (pairT (unitMask (S L) b₁) (pairT (pairT (S L) (S p)) (pairT (S m) (S L))))) := by
      ipra_eval [frobPacketGramOuterBody, unitMaskBody, subst_sumF_app, subst_pairT, subst_unitMask, subst_inst2]
    have hR : Δ ⊢[PRAAx] inst2 totMulBody b₁ (pairT (S L) (S m)) ≐
        inst2 totBody b₁ (S L) * S m := by
      simp only [totMulBody, inst2, PTm.subst_mul, subst_sndT,
        Syn.subst_subst, Syn.subst_var]
      rw [subst_comp_fst_inst2]
      exact congrMul (congrInst2 totBody (.eqRefl b₁) (fst_pair (S L) (S m))) (snd_pair (S L) (S m))
    have hcase : Δ ⊢[PRAAx]
        ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) (S L)
          (pairT b₁ (pairT (unitMask (S L) b₁) (pairT (pairT (S L) (S p)) (pairT (S m) (S L))))) ≐
        inst2 totBody b₁ (S L) * S m := by
      rw [inst2_tot]
      refine .orE (eq_or_ne (gcd b₁ (S L)) one) ?_ ?_
      · let Δ1 := (gcd b₁ (S L) ≐ one) :: Δ
        have hmask1 : Δ1 ⊢[PRAAx] unitMask (S L) b₁ ≐ one :=
          eqb_of_eq Prf.hyp0
        have hstep : Δ1 ⊢[PRAAx]
            ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) (S L)
              (pairT b₁ (pairT (unitMask (S L) b₁) (pairT (pairT (S L) (S p)) (pairT (S m) (S L))))) ≐
            ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) (S L)
              (pairT b₁ (pairT one (pairT (pairT (S L) (S p)) (pairT (S m) (S L))))) := by
          ipra_congr (ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) (var 0)
            (pairT (var 1) (pairT (var 2) (pairT (pairT (var 0) (var 3)) (pairT (var 4) (var 0))))) : PTm 5)
            with [.eqRefl (S L), .eqRefl b₁, hmask1, .eqRefl (S p), .eqRefl (S m)]
            using [subst_sumF_app, subst_pairT]
        have hSL : S L = monus (pw (S p) (S m)) one := by
          simp [S, L, PTm.subst_monus]
        have hLw : Δ1 ⊢[PRAAx] le two (monus (pw (S p) (S m)) one) := hL.wk
        have hum := unit_frobMatchSum_eq (p := S p) (m := S m) (b := b₁)
          hp.wk hm.wk hLw (by simpa only [← hSL] using Prf.hyp0)
        rw [← hSL] at hum
        exact hstep.eqTrans (hum.eqTrans
          ((one_mul (S m)).eqSymm.eqTrans (congrMul (eqb_of_eq Prf.hyp0).eqSymm (.eqRefl _))))
      · let Δ0 := neg (gcd b₁ (S L) ≐ one) :: Δ
        have hmask0 : Δ0 ⊢[PRAAx] unitMask (S L) b₁ ≐ zero :=
          eqb_of_ne Prf.hyp0
        have hzero : Δ0 ⊢[PRAAx]
            ap2 (sumF (frobPacketGramInnerBody unitMaskBody)) (S L)
              (pairT b₁ (pairT (unitMask (S L) b₁) (pairT (pairT (S L) (S p)) (pairT (S m) (S L))))) ≐
            zero := by
          refine sum_zero_of_bounded (frobPacketGramInnerBody unitMaskBody) _ (S L) ?_
          ipra_enter [hb'] with [hmask0] using [subst_inst2, subst_pairT, subst_unitMask, subst_frobMatchCount]
          let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
          let b' : PTm (n + 1 + 1) := var 0
          let Δb := lt b' (S2 (S L)) :: List.map Fm.shift Δ0
          have hev : Δb ⊢[PRAAx]
              inst2 (frobPacketGramInnerBody unitMaskBody) b'
                (pairT (S2 b₁) (pairT (unitMask (S2 (S L)) (S2 b₁))
                  (pairT (pairT (S2 (S L)) (S2 (S p))) (pairT (S2 (S m)) (S2 (S L)))))) ≐
              unitMask (S2 (S L)) (S2 b₁) * unitMask (S2 (S L)) b' *
                frobMatchCount (S2 (S L)) (S2 (S p)) (S2 (S m)) (S2 b₁) b' := by
            ipra_eval [frobPacketGramInnerBody, unitMaskBody, subst_unitMask, subst_frobMatchCount, subst_pairT]
          have hz : Δb ⊢[PRAAx]
              unitMask (S2 (S L)) (S2 b₁) * unitMask (S2 (S L)) b' *
                frobMatchCount (S2 (S L)) (S2 (S p)) (S2 (S m)) (S2 b₁) b' ≐ zero :=
            (congrMul (congrMul hmask0 (.eqRefl _)) (.eqRefl _)).eqTrans
              ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))
          exact hev.eqTrans hz
        exact hzero.eqTrans ((zero_mul (S m)).eqSymm.eqTrans
          (congrMul (eqb_of_ne Prf.hyp0).eqSymm (.eqRefl _)))
    exact h1.eqTrans (hcase.eqTrans hR.eqSymm)
  exact hcongr.eqTrans (mul_comm (phi L) m)

/-- Primitive (unit-mask) packet Gram projection modulo `E_{L*K}`:
`E_{L*K} * embedVector L K (frobPacketPairingAvg unitMaskBody unitMaskBody L p m L L) ≐
 (m * φ(L)) · E_{L*K}` for `L = p^m - 1`. -/
theorem unit_frobPacketPairingAvg_mul_projector {p m K : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le two (monus (pw p m) one)) :
    let L := monus (pw p m) one
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K))
        (embedVector L K (frobPacketPairingAvg unitMaskBody unitMaskBody L p m L L)) ≐
      rationalScale (L * K) (natCode (m * phi L)) (rationalProjector (L * K)) := by
  let L := monus (pw p m) one
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans Common.one_le_two hL
  have hpL : Γ ⊢[PRAAx] rem (pw p m) L ≐ one :=
    (OrderPower.cong_m hp (pos_of_one_le hm)).eqTrans (OrderPower.rem_one_small hL)
  refine (frobPacketPairingAvg_mul_projector unitMaskBody unitMaskBody L K p m L L hL1 hK hm hpL).eqTrans ?_
  ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
    with [.eqRefl (L * K), unit_frobPacketGramCount_eq hp hm hL, .eqRefl _]
    using [subst_rationalScale, subst_natCode]

#print axioms embedVector_unitInvariant
#print axioms embedVector_unitInvariant_readout
#print axioms embedVector_unitInvariant_conjugate
#print axioms embedVector_unitInvariant_product
#print axioms frobHitCount_frob_mul
#print axioms frobOrbitVec_frob_left
#print axioms frobOrbitVec_frob_right
#print axioms frobHitCount_periodic
#print axioms frobOrbitVec_periodic
#print axioms frobHitCount_unit_mul
#print axioms unit_full_frob_orbit
#print axioms unit_frobPairingAvg_mul_projector_same_orbit
#print axioms frobPacketVec_at
#print axioms frobPacketPairingAvg_at
#print axioms frobPacketVec_unitInvariant
#print axioms frobPacketPairingAvg_mul_projector
#print axioms frobPacketPairingAvg_mul_projector_disjoint
#print axioms unitMask_unitInvariant
#print axioms unit_frobMatchSum_eq
#print axioms unit_frobPacketGramCount_eq
#print axioms unit_frobPacketPairingAvg_mul_projector

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
