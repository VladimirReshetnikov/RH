import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusPacketProjection
import IPRADerivations.Algebra.FiniteAlgebra.CyclicAssociativity
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRotation
import IPRADerivations.Core.ProdLemmas

/-! # Multi-factor Frobenius pairing products, orbit equivalence, and primitive packet projection

Continues `FrobeniusPacketProjection.lean` and `single_place_packets.md`
(§§"Irreducible factors and cyclic sums", "Squarefree labels by pairs of flags",
and "Rational arithmetic for the packets") inside `Prf PRAAx`, with zero `GRH/` imports:

- Section A — Frobenius-orbit equivalence and unit-action equivariance (`8` theorems):
  `sameFrobOrbit_refl`, `sameFrobOrbit_symm`, `sameFrobOrbit_trans`,
  `sameFrobOrbit_unit_mul`, `sameFrobOrbit_of_unit_mul`, `frobMatchCount_unit_mul`,
  `unit_preserves_div_zero`, `unit_preserves_coprime`.
- Section B — Primitive Frobenius packet = `m · C_L(e)` via Ramanujan sums (`6` theorems):
  `unitOrbitVec_at`, `unit_frobPacketHit_eq_mul_unitOrbitHit`,
  `unit_frobPacketVec_eq_scale_unitOrbitVec`, `unitOrbitVec_unitInvariant`,
  `unitOrbitVec_mul_projector`, `unit_frobPacketVec_mul_projector`.
- Section C — Multi-factor embedded Frobenius pairing products and weighted sums modulo `E_L`
  (`7` theorems):
  `multiFrobPairingProd_zero`, `multiFrobPairingProd_succ`,
  `multiFrobPairingProd_mul_projector`, `multiFrobPairingProd_mul_projector_all_match`,
  `multiFrobPairingProd_mul_projector_mismatch`,
  `weightedMultiFrobPairingSum_mul_projector`,
  `weightedMultiFrobPairingSum_mul_projector_unique_match`. -/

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
  (modSub subst_modSub modSub_lt rem_add_modSub rem_idem)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_pow_left coprime_mul_left gcd_comm_one gauss dvd_of_eq' eq_of_dvd' dvd_trans')
open LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks (unitMask subst_unitMask)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (inverseResidue inverse_residue_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace (signed)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add subst_add add_guard multiply subst_multiply multiply_guard)
open RationalAlgebra (add_congr multiply_congr positive_product)
open RationalDivision (rationalEq_of_eq divide_congr)
open RationalIntegerNormalization
  (normalize subst_normalize normalize_preserves_value integerCode subst_integerCode)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)
open RationalRepresentations (represents_add represents_multiply)
open RationalSignedInteger (natCode subst_natCode natCode_represents natCode_congr normalize_one)
open private frobHitBody frobMatchBody frobMatchBody_at from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusOrbitOrthogonality
open private frobPacketHitBody from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusPacketProjection

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local substitution, arithmetic, and cyclic-algebra helpers -/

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

private theorem subst_prodF_app {m k : ℕ} (σ : Fin m → PTm k) (f : PTm 2) (N x : PTm m) :
    Syn.subst σ (ap2 (prodF f) N x) = ap2 (prodF f) (Syn.subst σ N) (Syn.subst σ x) := by
  simp [subst_ap2]

private theorem subst_one_local {m k : ℕ} (σ : Fin m → PTm k) :
    Syn.subst σ (one : PTm m) = one := by
  simp [one]

private theorem subst_vec2 {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    (fun i => Syn.subst σ (![a, b] i)) = ![Syn.subst σ a, Syn.subst σ b] := by
  funext i; fin_cases i <;> rfl

private theorem subst_vec2_comp {k₁ k₂ k₃ : ℕ} (σ₂ : Fin k₂ → PTm k₃)
    (σ₁ : Fin k₁ → PTm k₂) (a b : PTm k₁) :
    (fun i => Syn.subst σ₂ (Syn.subst σ₁ (![a, b] i))) =
      ![Syn.subst σ₂ (Syn.subst σ₁ a), Syn.subst σ₂ (Syn.subst σ₁ b)] := by
  funext i; fin_cases i <;> rfl

private theorem hss {m : ℕ} (t : PTm m) :
    Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) t) =
      Syn.subst (fun k => var k.succ.succ) t := by
  rw [Syn.subst_subst]; rfl

private theorem pos_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le ha

private theorem shift_le_one {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    List.map Fm.shift Γ ⊢[PRAAx] le one (Syn.subst (fun k => var k.succ) a) := by
  simpa only [Fm.shift, subst_le, subst_one_local] using Prf.shift h

private theorem shift_gcd_one {a b : PTm n} (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    List.map Fm.shift Γ ⊢[PRAAx]
      gcd (Syn.subst (fun k => var k.succ) a) (Syn.subst (fun k => var k.succ) b) ≐ one := by
  simpa only [Fm.shift, Fm.subst_eq, Gcd.subst_gcd, subst_one_local] using Prf.shift h

private theorem shift_rem_pw {p m M : PTm n} (h : Γ ⊢[PRAAx] rem (pw p m) M ≐ one) :
    List.map Fm.shift Γ ⊢[PRAAx]
      rem (pw (Syn.subst (fun k => var k.succ) p) (Syn.subst (fun k => var k.succ) m))
        (Syn.subst (fun k => var k.succ) M) ≐ one := by
  simpa only [Fm.shift, Fm.subst_eq, subst_rem, subst_pw_local, subst_one_local] using Prf.shift h

private theorem le_succ_local (a : PTm n) : Γ ⊢[PRAAx] le a (succ a) :=
  le_of_eq_add (succ_eq_add_one a)

private theorem split_at_lt {M k : PTm n} (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] M ≐ k + one + monus M (succ k) :=
  (eq_add_of_le hk).eqTrans (by ipra_ring)

private theorem eqb_symm (x y : PTm n) : Γ ⊢[PRAAx] eqb x y ≐ eqb y x :=
  .orE (eq_or_ne x y)
    ((eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq Prf.hyp0.eqSymm).eqSymm)
    ((eqb_of_ne Prf.hyp0).eqTrans
      (eqb_of_ne (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))).eqSymm)

private theorem gcd_pos_left {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] gcd a b ≐ succ (pred (gcd a b)) :=
  Common.pos_of_one_le (le_congr (.eqRefl one) (Gcd.gcd_comm b a)
    (Common.one_le_of_pos (Euler.gcd_positive_of_right ha)))

private theorem signed_congr_left {P₁ P₂ k : PTm n} (h : Γ ⊢[PRAAx] P₁ ≐ P₂) :
    Γ ⊢[PRAAx] ZT.eq (signed P₁ k) (signed P₂ k) := by
  have hp : ∀ side : Bool, Γ ⊢[PRAAx]
      AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace.part side P₁ k ≐
      AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace.part side P₂ k := fun side =>
    congrAp2 (sumF (AnalyticNumberTheory.GRH.TerminalVacuumRamanujanTrace.partBody side))
      (congrSucc h) (congrPairT h (.eqRefl k))
  exact ZT.eq_of_parts (hp true) (hp false)

private theorem subst_comp_fst_inst2 {k₁ : ℕ} (a b c : PTm k₁) (f : PTm 2) :
    Syn.subst (fun i => Syn.subst ![a, pairT b c] (![var 0, fstT (var 1)] i)) f =
      inst2 f a (fstT (pairT b c)) := by
  congr 1; funext i; fin_cases i <;> simp [Syn.subst_var, subst_fstT]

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

private theorem eq_of_mul_eq_mul_left_pos {c a b : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] c * a ≐ c * b) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (lt_or_le a b) ?_ (.orE (lt_or_le b a) ?_ ?_)
  · have hlt : (lt a b) :: Γ ⊢[PRAAx] lt (c * a) (c * b) :=
      Order.mul_lt_mul_left hc.wk Prf.hyp0
    exact .botE _ (lt_irrefl (c * b) .bot (le_congr (congrSucc h.wk) (.eqRefl _) hlt))
  · have hlt : (lt b a) :: (le b a) :: Γ ⊢[PRAAx] lt (c * b) (c * a) :=
      Order.mul_lt_mul_left hc.wk.wk Prf.hyp0
    exact .botE _ (lt_irrefl (c * a) .bot (le_congr (congrSucc h.wk.wk.eqSymm) (.eqRefl _) hlt))
  · exact le_antisymm Prf.hyp0 Prf.hyp1

private theorem zt_mul_cancel_nat {c : PTm n} {x y : ZT n}
    (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat c * x) (ZT.ofNat c * y)) :
    Γ ⊢[PRAAx] ZT.eq x y := by
  have hnat : Γ ⊢[PRAAx] c * (x.pos + y.neg) ≐ c * (y.pos + x.neg) := by
    have heq := ZT.toZ_eq h
    have hz : ZT.toZ Γ (ZT.ofNat (c * (x.pos + y.neg))) =
        ZT.toZ Γ (ZT.ofNat (c * (y.pos + x.neg))) := by
      simp only [ZT.toZ_mul, ZT.toZ_ofNat] at heq
      simp only [ZT.toZ] at heq
      simp only [ZT.toZ_ofNat, Q.mk_mul, Q.mk_add, map_mul, map_add]
      calc Groth.ι (Q.mk Γ c) * (Groth.ι (Q.mk Γ x.pos) + Groth.ι (Q.mk Γ y.neg))
          = Groth.ι (Q.mk Γ c) * (Groth.ι (Q.mk Γ x.pos) - Groth.ι (Q.mk Γ x.neg))
            + Groth.ι (Q.mk Γ c) * (Groth.ι (Q.mk Γ x.neg) + Groth.ι (Q.mk Γ y.neg)) := by ring
        _ = Groth.ι (Q.mk Γ c) * (Groth.ι (Q.mk Γ y.pos) - Groth.ι (Q.mk Γ y.neg))
            + Groth.ι (Q.mk Γ c) * (Groth.ι (Q.mk Γ x.neg) + Groth.ι (Q.mk Γ y.neg)) := by rw [heq]
        _ = Groth.ι (Q.mk Γ c) * (Groth.ι (Q.mk Γ y.pos) + Groth.ι (Q.mk Γ x.neg)) := by ring
    exact ZT.ofNat_inj (ZT.derive hz)
  have hxy := eq_of_mul_eq_mul_left_pos hc hnat
  apply ZT.derive
  have hx := natEq hxy
  simp only [Q.mk_add, map_add] at hx
  simp only [ZT.toZ]
  linear_combination hx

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

private theorem gcd_scale_right {a b K : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] gcd (a * K) (b * K) ≐ gcd a b * K := by
  have hap := pos_of_one_le ha
  have hKp := pos_of_one_le hK
  have hgp : Γ ⊢[PRAAx] gcd a b ≐ succ (pred (gcd a b)) :=
    gcd_pos_left hap
  have haKp : Γ ⊢[PRAAx] a * K ≐ succ (pred (a * K)) :=
    pos_of_one_le (positive_product ha hK)
  have hgKp : Γ ⊢[PRAAx] gcd (a * K) (b * K) ≐ succ (pred (gcd (a * K) (b * K))) :=
    gcd_pos_left haKp
  have hgd := gcd_dvd_at hgp
  have hgKd := gcd_dvd_at hgKp
  have h1 : Γ ⊢[PRAAx] dvd (gcd a b * K) (gcd (a * K) (b * K)) := by
    have da : Γ ⊢[PRAAx] dvd (gcd a b * K) (a * K) :=
      dvd_of_multiple (k := quo a (gcd a b))
        ((congrMul (eq_of_dvd' hgp hgd.andE₁) (.eqRefl K)).eqTrans (by ipra_ring))
    have db : Γ ⊢[PRAAx] dvd (gcd a b * K) (b * K) :=
      dvd_of_multiple (k := quo b (gcd a b))
        ((congrMul (eq_of_dvd' hgp hgd.andE₂) (.eqRefl K)).eqTrans (by ipra_ring))
    exact gcd_greatest_of_dvd da db
  have h2 : Γ ⊢[PRAAx] dvd (gcd (a * K) (b * K)) (gcd a b * K) := by
    have hK_dvd : Γ ⊢[PRAAx] dvd K (gcd (a * K) (b * K)) :=
      gcd_greatest_of_dvd (dvd_of_multiple (mul_comm a K)) (dvd_of_multiple (mul_comm b K))
    let q := quo (gcd (a * K) (b * K)) K
    have hq_eq : Γ ⊢[PRAAx] gcd (a * K) (b * K) ≐ q * K :=
      (eq_of_dvd' hKp hK_dvd).eqTrans (mul_comm K q)
    have hqp : Γ ⊢[PRAAx] q ≐ succ (pred q) :=
      pos_of_one_le (by
        refine .orE (zero_or_succ q) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
        have hz := hq_eq.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0)
        exact .botE _ (lt_zero_absurd _ (le_congr (.eqRefl _) hz (Common.one_le_of_pos hgKp.wk))))
    have hqKp : Γ ⊢[PRAAx] q * K ≐ succ (pred (q * K)) :=
      pos_of_one_le (positive_product (Common.one_le_of_pos hqp) hK)
    have hqa : Γ ⊢[PRAAx] dvd q a := by
      have hmul : Γ ⊢[PRAAx] dvd (q * K) (a * K) := dvd_congr_left hq_eq hgKd.andE₁
      have hmul_eq : Γ ⊢[PRAAx] a * K ≐ (q * quo (a * K) (q * K)) * K :=
        (eq_of_dvd' hqKp hmul).eqTrans (by ipra_ring)
      exact dvd_of_multiple (eq_of_mul_eq_mul_left_pos hK
        ((mul_comm K a).eqTrans (hmul_eq.eqTrans (mul_comm _ K))))
    have hqb : Γ ⊢[PRAAx] dvd q b := by
      have hmul : Γ ⊢[PRAAx] dvd (q * K) (b * K) := dvd_congr_left hq_eq hgKd.andE₂
      have hmul_eq : Γ ⊢[PRAAx] b * K ≐ (q * quo (b * K) (q * K)) * K :=
        (eq_of_dvd' hqKp hmul).eqTrans (by ipra_ring)
      exact dvd_of_multiple (eq_of_mul_eq_mul_left_pos hK
        ((mul_comm K b).eqTrans (hmul_eq.eqTrans (mul_comm _ K))))
    have hqg : Γ ⊢[PRAAx] dvd q (gcd a b) := gcd_greatest_of_dvd hqa hqb
    exact dvd_congr_left hq_eq.eqSymm
      (dvd_of_multiple (k := quo (gcd a b) q)
        ((congrMul (eq_of_dvd' hqp hqg) (.eqRefl K)).eqTrans (by ipra_ring)))
  have hgK_pos : Γ ⊢[PRAAx] gcd a b * K ≐ succ (pred (gcd a b * K)) :=
    pos_of_one_le (positive_product (Common.one_le_of_pos hgp) hK)
  exact le_antisymm
    (le_congr hgKp.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left hgKp h2) hgK_pos))
    (le_congr hgK_pos.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left hgK_pos h1) hgKp))

private theorem gcd_unit_mul_right {L u e : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hu : Γ ⊢[PRAAx] gcd u L ≐ one) :
    Γ ⊢[PRAAx] gcd L (rem (u * e) L) ≐ gcd L e := by
  have hLp := pos_of_one_le hL
  have hrem : Γ ⊢[PRAAx] gcd L (rem (u * e) L) ≐ gcd L (u * e) :=
    (Gcd.gcd_comm L (rem (u * e) L)).eqTrans
      ((Gcd.gcd_rem (u * e) L).eqTrans (Gcd.gcd_comm (u * e) L))
  have h1p : Γ ⊢[PRAAx] gcd L (u * e) ≐ succ (pred (gcd L (u * e))) :=
    gcd_pos_left hLp
  have h2p : Γ ⊢[PRAAx] gcd L e ≐ succ (pred (gcd L e)) :=
    gcd_pos_left hLp
  have hd1 := gcd_dvd_at h1p
  have hd2 := gcd_dvd_at h2p
  have hle1 : Γ ⊢[PRAAx] dvd (gcd L e) (gcd L (u * e)) :=
    gcd_greatest_of_dvd hd2.andE₁
      (dvd_trans_all hd2.andE₂ (dvd_of_multiple (mul_comm u e)))
  have hle2 : Γ ⊢[PRAAx] dvd (gcd L (u * e)) (gcd L e) := by
    have hcop_ug : Γ ⊢[PRAAx] gcd u (gcd L (u * e)) ≐ one :=
      Gcd.coprime_divisors hu (LeanProofs.IPRA.dvd_refl u) hd1.andE₁
    have hcop_gu : Γ ⊢[PRAAx] gcd (gcd L (u * e)) u ≐ one :=
      (Gcd.gcd_comm (gcd L (u * e)) u).eqTrans hcop_ug
    have hde : Γ ⊢[PRAAx] dvd (gcd L (u * e)) e :=
      gauss h1p hcop_gu hd1.andE₂
    exact gcd_greatest_of_dvd hd1.andE₁ hde
  exact hrem.eqTrans (le_antisymm
    (le_congr h1p.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left h1p hle2) h2p))
    (le_congr h2p.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left h2p hle1) h1p)))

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

private theorem rationalScale_one_projector (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rationalScale P (natCode one) (rationalProjector P) ≐ rationalProjector P := by
  refine packed_vectors_eq_of_entries P _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hP] using [subst_rationalScale, subst_natCode, subst_rationalProjector]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: List.map Fm.shift Γ
  have h1 := (rational_scale_at (S P) (natCode one) (rationalProjector (S P)) c hc).eqTrans
    (multiply_congr (.eqRefl _) (rationalProjector_at (S P) c hc))
  have hwf := normalize_well_formed (signed (S P) c) (S P) hP
  have hmul : Δ ⊢[PRAAx]
      multiply (natCode one) (normalize (signed (S P) c) (S P)) ≐
      normalize (signed (S P) c) (S P) :=
    wellFormed_eq_of_represents (positive_product (le_refl one) hP) hP
      (multiply_guard _ _) hwf
      (represents_multiply _ _ _ _ _ _ (natCode_represents one)
        (normalize_preserves_value _ _ hP))
      (normalize_preserves_value _ _ hP)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_succ, Q.mk_zero, map_mul, map_add, map_one, map_zero]
        ring)
  exact h1.eqTrans (hmul.eqTrans (rationalProjector_at (S P) c hc).eqSymm)

private theorem rationalScale_mul_any (M α β : PTm n) (E : PTm n) :
    Γ ⊢[PRAAx] rationalScale M α (rationalScale M β E) ≐
      rationalScale M (multiply α β) E := by
  refine packed_vectors_eq_of_entries M _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalScale, subst_multiply]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S M) :: List.map Fm.shift Γ
  have hL := (rational_scale_at (S M) (S α) (rationalScale (S M) (S β) (S E)) c hc).eqTrans
    (multiply_congr (.eqRefl _) (rational_scale_at (S M) (S β) (S E) c hc))
  have hR := rational_scale_at (S M) (multiply (S α) (S β)) (S E) c hc
  have heq : Δ ⊢[PRAAx] multiply (S α) (multiply (S β) (entry (S E) c)) ≐
      multiply (multiply (S α) (S β)) (entry (S E) c) :=
    (RationalAlgebra.multiply_associative (S α) (S β) (entry (S E) c)).eqSymm
  exact hL.eqTrans (heq.eqTrans hR.eqSymm)

private theorem projector_mul_basis_zero {P : PTm n} (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (rationalProjector P) (rationalBasis P zero) ≐
      rationalProjector P := by
  refine packed_vectors_eq_of_entries P _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hP]
    using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector, subst_rationalBasis]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: List.map Fm.shift Γ
  have hPp := pos_of_one_le hP
  have hcm : Δ ⊢[PRAAx] rem (zero + c) (S P) ≐ c :=
    (congrAp2 remF (zero_add c) (.eqRefl _)).eqTrans (Division.div_mod_of_lt hPp hc).andE₂
  have h1 : Δ ⊢[PRAAx]
      entry (rationalProduct (cyclicTensor (S P)) (S P) (rationalProjector (S P)) (rationalBasis (S P) zero)) c ≐
      entry (rationalProduct (cyclicTensor (S P)) (S P) (rationalBasis (S P) zero) (rationalProjector (S P))) c :=
    entry_congr (cyclic_product_comm (S P) (rationalProjector (S P)) (rationalBasis (S P) zero)) (.eqRefl c)
  have h2 : Δ ⊢[PRAAx]
      entry (rationalProduct (cyclicTensor (S P)) (S P) (rationalBasis (S P) zero) (rationalProjector (S P))) c ≐
      entry (rationalProduct (cyclicTensor (S P)) (S P) (rationalBasis (S P) zero) (rationalProjector (S P))) (rem (zero + c) (S P)) :=
    entry_congr (.eqRefl _) hcm.eqSymm
  have h3 := cyclic_basis_rotation (S P) zero (rationalProjector (S P)) c (Order.zero_lt_of_eq_succ hPp) hc
  have hwf := normalize_well_formed (signed (S P) c) (S P) hP
  have hrec := (RationalDivision.recode_eq_of_rationalEq
      (rationalEq_of_eq (rationalProjector_at (S P) c hc))).eqTrans
    (normalize_fixed_point _ hwf)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (hrec.eqTrans (rationalProjector_at (S P) c hc).eqSymm)))

private theorem projector_embedded_basis_zero {L K a : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a L) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (rationalBasis L a))) zero ≐
      normalize (signed (L * K) (a * K)) (L * K) := by
  have hLK : Γ ⊢[PRAAx] le one (L * K) := positive_product hL hK
  have hLKp := pos_of_one_le hLK
  have haK_lt : Γ ⊢[PRAAx] lt (a * K) (L * K) :=
    Order.mul_lt_mul_right hK ha
  let j := modSub (L * K) zero (a * K)
  have hj_lt : Γ ⊢[PRAAx] lt j (L * K) := modSub_lt hLKp zero (a * K)
  have hrem0 : Γ ⊢[PRAAx] rem (a * K + j) (L * K) ≐ zero :=
    (rem_add_modSub hLKp zero (a * K)).eqTrans (rem_zero (L * K))
  have hcomm : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (rationalBasis L a)) ≐
      rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalBasis (L * K) (a * K)) (rationalProjector (L * K)) := by
    refine (cyclic_product_comm (L * K) _ _).eqTrans ?_
    ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (L * K), embedVector_basis L K a hK ha, .eqRefl _]
      using [subst_rationalProduct, subst_cyclicTensor]
  have hrot := (entry_congr hcomm (.eqRefl zero)).eqTrans
    ((entry_congr (.eqRefl _) hrem0.eqSymm).eqTrans
      (cyclic_basis_rotation (L * K) (a * K) (rationalProjector (L * K)) j haK_lt hj_lt))
  have hnorm : Γ ⊢[PRAAx] normalize (signed (L * K) j) (L * K) ≐
      normalize (signed (L * K) (a * K)) (L * K) :=
    normalize_congr_cross hLK hLK (by
      apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (signed_modSub_zero hLK (a * K))])
  have hrec := (RationalDivision.recode_eq_of_rationalEq
      (rationalEq_of_eq ((rationalProjector_at (L * K) j hj_lt).eqTrans hnorm))).eqTrans
    (normalize_fixed_point _ (normalize_well_formed _ _ hLK))
  exact hrot.eqTrans hrec

private theorem signed_embed_unit_mul {L K u e : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hK : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] gcd u L ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (phi L) * signed (L * K) (rem (u * e) L * K))
      (ZT.ofNat (phi (L * K)) * signed L e) := by
  have hLp := pos_of_one_le hL
  have hKp := pos_of_one_le hK
  have hLK : Γ ⊢[PRAAx] le one (L * K) := positive_product hL hK
  let g := gcd L e
  let q₀ := quo L g
  have hgp : Γ ⊢[PRAAx] g ≐ succ (pred g) := gcd_pos_left hLp
  have hq₀_eq : Γ ⊢[PRAAx] L ≐ g * q₀ := eq_of_dvd' hgp (gcd_dvd_at hgp).andE₁
  have hq₀_pos : Γ ⊢[PRAAx] q₀ ≐ succ (pred q₀) :=
    DiophantineNumberTheory.Coprime.pos_of_eq_mul hLp hq₀_eq
  have hphi_q₀_pos : Γ ⊢[PRAAx] le one (phi q₀) :=
    Common.one_le_of_pos (Order.phi_pos hq₀_pos)
  have hgLK : Γ ⊢[PRAAx] gcd (L * K) (rem (u * e) L * K) ≐ g * K :=
    (gcd_scale_right hL hK).eqTrans (congrMul (gcd_unit_mul_right hL hu) (.eqRefl K))
  have hqLK : Γ ⊢[PRAAx] quo (L * K) (gcd (L * K) (rem (u * e) L * K)) ≐ q₀ :=
    (congrAp2 quoF (.eqRefl _) hgLK).eqTrans
      ((congrAp2 quoF (mul_comm L K) (mul_comm g K)).eqTrans
        (Division.quo_mul_mul (c := pred g) (f := pred K) hgp hKp))
  have hH1 := holder_formula hLK (rem (u * e) L * K)
  have hH1' : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (phi q₀) * signed (L * K) (rem (u * e) L * K))
      (ZT.ofNat (phi (L * K)) * signed q₀ one) := by
    apply ZT.derive
    have he := ZT.toZ_eq hH1
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at he ⊢
    have hph : Groth.ι (Q.mk Γ (phi (quo (L * K) (gcd (L * K) (rem (u * e) L * K))))) =
        Groth.ι (Q.mk Γ (phi q₀)) :=
      natEq (congrAp2 (sumF totBody) hqLK hqLK)
    have hs : ZT.toZ Γ (signed (quo (L * K) (gcd (L * K) (rem (u * e) L * K))) one) =
        ZT.toZ Γ (signed q₀ one) :=
      ZT.toZ_eq (signed_congr_left hqLK)
    rw [hph, hs] at he
    exact he
  have hH2 := holder_formula hL e
  refine zt_mul_cancel_nat hphi_q₀_pos ?_
  apply ZT.derive
  have e1 := ZT.toZ_eq hH1'
  have e2 := ZT.toZ_eq hH2
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e1 e2 ⊢
  calc Groth.ι (Q.mk Γ (phi q₀)) * (Groth.ι (Q.mk Γ (phi L)) * ZT.toZ Γ (signed (L * K) (rem (u * e) L * K)))
      = Groth.ι (Q.mk Γ (phi L)) * (Groth.ι (Q.mk Γ (phi q₀)) * ZT.toZ Γ (signed (L * K) (rem (u * e) L * K))) := by ring
    _ = Groth.ι (Q.mk Γ (phi L)) * (Groth.ι (Q.mk Γ (phi (L * K))) * ZT.toZ Γ (signed q₀ one)) := by rw [e1]
    _ = Groth.ι (Q.mk Γ (phi (L * K))) * (Groth.ι (Q.mk Γ (phi L)) * ZT.toZ Γ (signed q₀ one)) := by ring
    _ = Groth.ι (Q.mk Γ (phi (L * K))) * (Groth.ι (Q.mk Γ (phi q₀)) * ZT.toZ Γ (signed L e)) := by rw [← e2]
    _ = Groth.ι (Q.mk Γ (phi q₀)) * (Groth.ι (Q.mk Γ (phi (L * K))) * ZT.toZ Γ (signed L e)) := by ring

/-! ## Section A — Frobenius-orbit equivalence and unit-action equivariance -/

/-- Existential Frobenius-orbit equivalence modulo `M`:
`∃ h < m, b ≡ b' · p^h (mod M)`. -/
def sameFrobOrbit (M p m b b' : PTm n) : Fm PTm n :=
  Fm.ex (lt (var 0) (Syn.shift m) ⋏
    rem (Syn.shift b) (Syn.shift M) ≐ rem (Syn.shift b' * pw (Syn.shift p) (var 0)) (Syn.shift M))

theorem subst_sameFrobOrbit {k r : ℕ} (σ : Fin k → PTm r) (M p m b b' : PTm k) :
    (sameFrobOrbit M p m b b').subst σ =
      sameFrobOrbit (Syn.subst σ M) (Syn.subst σ p) (Syn.subst σ m)
        (Syn.subst σ b) (Syn.subst σ b') := by
  simp only [sameFrobOrbit, Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_lt,
    subst_rem, PTm.subst_mul, subst_pw_local, Syn.subst_var, Syn.up_zero, Syn.up_succ,
    Syn.subst_shift, Syn.shift_subst]

/-- Reflexivity of `sameFrobOrbit` (witness `h = 0`). -/
theorem sameFrobOrbit_refl {M p m b : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] sameFrobOrbit M p m b b := by
  let _ := hM
  unfold sameFrobOrbit
  refine .exI (t := zero) ?_
  have hlt : Γ ⊢[PRAAx] lt zero m := Order.zero_lt_of_eq_succ (pos_of_one_le hm)
  have heq : Γ ⊢[PRAAx] rem b M ≐ rem (b * pw p zero) M :=
    congrAp2 remF ((congrMul (.eqRefl b) (pw_zero p)).eqTrans (Common.mul_one_right b)).eqSymm (.eqRefl M)
  simpa only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_rem, PTm.subst_mul,
    subst_pw_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    Prf.andI hlt heq

/-- Symmetry of `sameFrobOrbit` whenever `p^m ≡ 1 (mod M)` (witness `rem (m - h₀) m`). -/
theorem sameFrobOrbit_symm {M p m b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (h : Γ ⊢[PRAAx] sameFrobOrbit M p m b b') :
    Γ ⊢[PRAAx] sameFrobOrbit M p m b' b := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  unfold sameFrobOrbit at h
  refine .exE h ?_
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let h₀ : PTm (n + 1) := var 0
  let Δ := (lt h₀ (S m) ⋏ rem (S b) (S M) ≐ rem (S b' * pw (S p) h₀) (S M)) :: List.map Fm.shift Γ
  have hM' : Δ ⊢[PRAAx] le one (S M) := (shift_le_one hM).wk
  have hm' : Δ ⊢[PRAAx] le one (S m) := (shift_le_one hm).wk
  have hpM' : Δ ⊢[PRAAx] rem (pw (S p) (S m)) (S M) ≐ one := (shift_rem_pw hpM).wk
  have hMp' : Δ ⊢[PRAAx] S M ≐ succ (pred (S M)) := pos_of_one_le hM'
  have hmp' : Δ ⊢[PRAAx] S m ≐ succ (pred (S m)) := pos_of_one_le hm'
  have hlt₀ : Δ ⊢[PRAAx] lt h₀ (S m) := Prf.andE₁ Prf.hyp0
  have heq₀ : Δ ⊢[PRAAx] rem (S b) (S M) ≐ rem (S b' * pw (S p) h₀) (S M) := Prf.andE₂ Prf.hyp0
  let h₁ := rem (monus (S m) h₀) (S m)
  have hh₁_lt : Δ ⊢[PRAAx] lt h₁ (S m) := (div_mod_at hmp').andE₂
  have hsum_m : Δ ⊢[PRAAx] h₀ + monus (S m) h₀ ≐ S m := (eq_add_of_le (le_of_lt hlt₀)).eqSymm
  have hpw_mod : Δ ⊢[PRAAx] rem (pw (S p) h₁) (S M) ≐ rem (pw (S p) (monus (S m) h₀)) (S M) :=
    (rem_pw_mod hM' hm' hpM').eqSymm
  have hmul1 : Δ ⊢[PRAAx] rem (S b * pw (S p) h₁) (S M) ≐
      rem (S b' * pw (S p) (h₀ + monus (S m) h₀)) (S M) := by
    have step1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp'
      (x := S b) (y := S b' * pw (S p) h₀) (x' := pw (S p) h₁) (y' := pw (S p) (monus (S m) h₀))
      heq₀ hpw_mod
    have hre : Δ ⊢[PRAAx] S b' * pw (S p) h₀ * pw (S p) (monus (S m) h₀) ≐
        S b' * pw (S p) (h₀ + monus (S m) h₀) :=
      (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_add _ _ _).eqSymm)
    exact step1.eqTrans (congrAp2 remF hre (.eqRefl _))
  have hmul2 : Δ ⊢[PRAAx] rem (S b' * pw (S p) (h₀ + monus (S m) h₀)) (S M) ≐ rem (S b') (S M) := by
    have h1 : Δ ⊢[PRAAx] rem (pw (S p) (S m)) (S M) ≐ rem one (S M) :=
      (rem_idem hMp').eqSymm.eqTrans (congrAp2 remF hpM' (.eqRefl _))
    exact (congrAp2 remF (congrMul (.eqRefl _) (congrPw (.eqRefl _) hsum_m)) (.eqRefl _)).eqTrans
      ((Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp'
        (x := S b') (y := S b') (x' := pw (S p) (S m)) (y' := one) (.eqRefl _) h1).eqTrans
        (congrAp2 remF (Common.mul_one_right (S b')) (.eqRefl _)))
  have heq₁ : Δ ⊢[PRAAx] rem (S b') (S M) ≐ rem (S b * pw (S p) h₁) (S M) :=
    (hmul1.eqTrans hmul2).eqSymm
  have hres : Δ ⊢[PRAAx] (sameFrobOrbit M p m b' b).subst (fun k => var k.succ) := by
    rw [subst_sameFrobOrbit]
    unfold sameFrobOrbit
    refine .exI (t := h₁) ?_
    simpa only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_rem, PTm.subst_mul,
      subst_pw_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      Prf.andI hh₁_lt heq₁
  exact hres

/-- Transitivity of `sameFrobOrbit` whenever `p^m ≡ 1 (mod M)`. -/
theorem sameFrobOrbit_trans {M p m b₁ b₂ b₃ : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hm : Γ ⊢[PRAAx] le one m)
    (hpM : Γ ⊢[PRAAx] rem (pw p m) M ≐ one)
    (h₁ : Γ ⊢[PRAAx] sameFrobOrbit M p m b₁ b₂)
    (h₂ : Γ ⊢[PRAAx] sameFrobOrbit M p m b₂ b₃) :
    Γ ⊢[PRAAx] sameFrobOrbit M p m b₁ b₃ := by
  have hMp := pos_of_one_le hM
  have hmp := pos_of_one_le hm
  unfold sameFrobOrbit at h₁
  refine .exE h₁ ?_
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let k₁ : PTm (n + 1) := var 0
  let Δ1 := (lt k₁ (S1 m) ⋏ rem (S1 b₁) (S1 M) ≐ rem (S1 b₂ * pw (S1 p) k₁) (S1 M)) ::
    List.map Fm.shift Γ
  have h₂_1 : Δ1 ⊢[PRAAx] sameFrobOrbit (S1 M) (S1 p) (S1 m) (S1 b₂) (S1 b₃) := by
    have hs : Δ1 ⊢[PRAAx] (sameFrobOrbit M p m b₂ b₃).shift := (Prf.shift h₂).wk
    simpa only [Fm.shift, subst_sameFrobOrbit] using hs
  unfold sameFrobOrbit at h₂_1
  refine .exE h₂_1 ?_
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let k₂ : PTm (n + 1 + 1) := var 0
  let Δ2 := (lt k₂ (S2 (S1 m)) ⋏ rem (S2 (S1 b₂)) (S2 (S1 M)) ≐
      rem (S2 (S1 b₃) * pw (S2 (S1 p)) k₂) (S2 (S1 M))) :: List.map Fm.shift Δ1
  have heq₁ : Δ2 ⊢[PRAAx] rem (S2 (S1 b₁)) (S2 (S1 M)) ≐
      rem (S2 (S1 b₂) * pw (S2 (S1 p)) (S2 k₁)) (S2 (S1 M)) := by
    simpa only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_rem, PTm.subst_mul, subst_pw_local] using
      (Prf.andE₂ (Prf.hyp (List.Mem.tail _ (List.Mem.head _)) : Δ2 ⊢[PRAAx] _))
  have heq₂ : Δ2 ⊢[PRAAx] rem (S2 (S1 b₂)) (S2 (S1 M)) ≐
      rem (S2 (S1 b₃) * pw (S2 (S1 p)) k₂) (S2 (S1 M)) := Prf.andE₂ Prf.hyp0
  let ksum := rem (k₂ + S2 k₁) (S2 (S1 m))
  have hM2 : Δ2 ⊢[PRAAx] le one (S2 (S1 M)) := (shift_le_one (shift_le_one hM).wk).wk
  have hm2 : Δ2 ⊢[PRAAx] le one (S2 (S1 m)) := (shift_le_one (shift_le_one hm).wk).wk
  have hpM2 : Δ2 ⊢[PRAAx] rem (pw (S2 (S1 p)) (S2 (S1 m))) (S2 (S1 M)) ≐ one :=
    (shift_rem_pw (shift_rem_pw hpM).wk).wk
  have hMp2 : Δ2 ⊢[PRAAx] S2 (S1 M) ≐ succ (pred (S2 (S1 M))) := pos_of_one_le hM2
  have hmp2 : Δ2 ⊢[PRAAx] S2 (S1 m) ≐ succ (pred (S2 (S1 m))) := pos_of_one_le hm2
  have hk_lt : Δ2 ⊢[PRAAx] lt ksum (S2 (S1 m)) := (div_mod_at hmp2).andE₂
  have hchain : Δ2 ⊢[PRAAx] rem (S2 (S1 b₁)) (S2 (S1 M)) ≐
      rem (S2 (S1 b₃) * pw (S2 (S1 p)) ksum) (S2 (S1 M)) := by
    have hstep := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ2) hMp2
      (x := S2 (S1 b₂)) (y := S2 (S1 b₃) * pw (S2 (S1 p)) k₂)
      (x' := pw (S2 (S1 p)) (S2 k₁)) (y' := pw (S2 (S1 p)) (S2 k₁))
      heq₂ (.eqRefl _)
    have hre : Δ2 ⊢[PRAAx]
        S2 (S1 b₃) * pw (S2 (S1 p)) k₂ * pw (S2 (S1 p)) (S2 k₁) ≐
        S2 (S1 b₃) * pw (S2 (S1 p)) (k₂ + S2 k₁) :=
      (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_add _ _ _).eqSymm)
    have hmod := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ2) hMp2
      (x := S2 (S1 b₃)) (y := S2 (S1 b₃))
      (x' := pw (S2 (S1 p)) (k₂ + S2 k₁)) (y' := pw (S2 (S1 p)) ksum)
      (.eqRefl _) (rem_pw_mod hM2 hm2 hpM2)
    exact heq₁.eqTrans (hstep.eqTrans ((congrAp2 remF hre (.eqRefl _)).eqTrans hmod))
  have hres : Δ2 ⊢[PRAAx] sameFrobOrbit (S2 (S1 M)) (S2 (S1 p)) (S2 (S1 m)) (S2 (S1 b₁)) (S2 (S1 b₃)) := by
    unfold sameFrobOrbit
    refine .exI (t := ksum) ?_
    simpa only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_rem, PTm.subst_mul,
      subst_pw_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      Prf.andI hk_lt hchain
  change Δ2 ⊢[PRAAx] (sameFrobOrbit M p m b₁ b₃).shift.shift
  simp only [Fm.shift, subst_sameFrobOrbit]
  exact hres

/-- Unit dilation preserves `sameFrobOrbit`. -/
theorem sameFrobOrbit_unit_mul {M p m u b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (h : Γ ⊢[PRAAx] sameFrobOrbit M p m b b') :
    Γ ⊢[PRAAx] sameFrobOrbit M p m (u * b) (u * b') := by
  let _ := hu
  unfold sameFrobOrbit at h
  refine .exE h ?_
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let h₀ : PTm (n + 1) := var 0
  let Δ := (lt h₀ (S m) ⋏ rem (S b) (S M) ≐ rem (S b' * pw (S p) h₀) (S M)) :: List.map Fm.shift Γ
  have hlt₀ : Δ ⊢[PRAAx] lt h₀ (S m) := Prf.andE₁ Prf.hyp0
  have heq₀ : Δ ⊢[PRAAx] rem (S b) (S M) ≐ rem (S b' * pw (S p) h₀) (S M) := Prf.andE₂ Prf.hyp0
  have hMp' : Δ ⊢[PRAAx] S M ≐ succ (pred (S M)) := pos_of_one_le (shift_le_one hM).wk
  have heq_u : Δ ⊢[PRAAx] rem (S u * S b) (S M) ≐ rem ((S u * S b') * pw (S p) h₀) (S M) :=
    (Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δ) hMp'
      (x := S u) (y := S u) (x' := S b) (y' := S b' * pw (S p) h₀) (.eqRefl _) heq₀).eqTrans
      (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _))
  have hres : Δ ⊢[PRAAx] (sameFrobOrbit M p m (u * b) (u * b')).subst (fun k => var k.succ) := by
    rw [subst_sameFrobOrbit]
    unfold sameFrobOrbit
    refine .exI (t := h₀) ?_
    simpa only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_rem, PTm.subst_mul,
      subst_pw_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      Prf.andI hlt₀ heq_u
  exact hres

/-- Unit dilation reflects `sameFrobOrbit` when `gcd u M = 1`. -/
theorem sameFrobOrbit_of_unit_mul {M p m u b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (h : Γ ⊢[PRAAx] sameFrobOrbit M p m (u * b) (u * b')) :
    Γ ⊢[PRAAx] sameFrobOrbit M p m b b' := by
  unfold sameFrobOrbit at h
  refine .exE h ?_
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let h₀ : PTm (n + 1) := var 0
  let Δ := (lt h₀ (Syn.shift m) ⋏
      rem (Syn.shift (u * b)) (Syn.shift M) ≐
      rem (Syn.shift (u * b') * pw (Syn.shift p) h₀) (Syn.shift M)) ::
    List.map Fm.shift Γ
  have hlt₀ : Δ ⊢[PRAAx] lt h₀ (S m) := Prf.andE₁ Prf.hyp0
  have heq_raw : Δ ⊢[PRAAx] rem (S u * S b) (S M) ≐ rem ((S u * S b') * pw (S p) h₀) (S M) := by
    have heq_raw0 : Δ ⊢[PRAAx] rem (Syn.shift (u * b)) (Syn.shift M) ≐
        rem (Syn.shift (u * b') * pw (Syn.shift p) h₀) (Syn.shift M) :=
      Prf.andE₂ Prf.hyp0
    have h1 : Syn.shift (u * b) = S u * S b := PTm.subst_mul _ u b
    have h2 : Syn.shift (u * b') = S u * S b' := PTm.subst_mul _ u b'
    rw [h1, h2] at heq_raw0
    exact heq_raw0
  have heq₀ : Δ ⊢[PRAAx] rem (S u * S b) (S M) ≐ rem (S u * (S b' * pw (S p) h₀)) (S M) :=
    heq_raw.eqTrans (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))
  have hM' : Δ ⊢[PRAAx] le one (S M) := (shift_le_one hM).wk
  have hu' : Δ ⊢[PRAAx] gcd (S u) (S M) ≐ one := (shift_gcd_one hu).wk
  have hcan : Δ ⊢[PRAAx] rem (S b) (S M) ≐ rem (S b' * pw (S p) h₀) (S M) :=
    rem_mul_unit_cancel hM' hu' heq₀
  have hres : Δ ⊢[PRAAx] (sameFrobOrbit M p m b b').subst (fun k => var k.succ) := by
    rw [subst_sameFrobOrbit]
    unfold sameFrobOrbit
    refine .exI (t := h₀) ?_
    simpa only [Fm.subst_and, Fm.subst_eq, subst_lt, subst_rem, PTm.subst_mul,
      subst_pw_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      Prf.andI hlt₀ hcan
  exact hres

/-- Unit dilation leaves `frobMatchCount` invariant. -/
theorem frobMatchCount_unit_mul {M p m u b b' : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] frobMatchCount M p m (u * b) (u * b') ≐ frobMatchCount M p m b b' := by
  unfold frobMatchCount
  refine sum_congr_bounded frobMatchBody frobMatchBody _ _ m ?_
  ipra_enter [hh] with [hM, hu] using [subst_inst2, subst_pairT, subst_rem, subst_pw_local, Gcd.subst_gcd]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let h : PTm (n + 1) := var 0
  let Δ := lt h (S m) :: List.map Fm.shift Γ
  have hu' : Δ ⊢[PRAAx] gcd (S u) (S M) ≐ one := by
    simpa only [subst_vec2] using hu
  have hre : Δ ⊢[PRAAx] (S u * S b') * pw (S p) h ≐ S u * (S b' * pw (S p) h) := mul_assoc _ _ _
  exact (frobMatchBody_at (S M) (S p) (S u * S b) (S u * S b') h).eqTrans
    ((Common.congrEqb (.eqRefl _) (congrAp2 remF hre (.eqRefl _))).eqTrans
      ((rem_mul_unit_eq_eqb hM hu').eqTrans
        (frobMatchBody_at (S M) (S p) (S b) (S b') h).eqSymm))

/-- Unit dilation preserves the divisibility indicator `[M ∣ d · b]`. -/
theorem unit_preserves_div_zero {M u d b : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] eqb (rem (d * (u * b)) M) zero ≐ eqb (rem (d * b) M) zero := by
  have hre : Γ ⊢[PRAAx] rem (d * (u * b)) M ≐ rem (u * (d * b)) M :=
    congrAp2 remF (by ipra_ring) (.eqRefl M)
  have hz : Γ ⊢[PRAAx] rem (u * zero) M ≐ zero :=
    (congrAp2 remF (mul_zero u) (.eqRefl M)).eqTrans (rem_zero M)
  have hz0 : Γ ⊢[PRAAx] rem zero M ≐ zero := rem_zero M
  exact (Common.congrEqb hre hz.eqSymm).eqTrans
    ((rem_mul_unit_eq_eqb hM hu (x := d * b) (y := zero)).eqTrans
      (Common.congrEqb (.eqRefl _) hz0))

/-- Unit dilation preserves `unitMask M b = [gcd(b, M) = 1]`. -/
theorem unit_preserves_coprime {M u b : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] unitMask M (u * b) ≐ unitMask M b := by
  let _ := hM
  unfold unitMask
  refine .orE (eq_or_ne (gcd b M) one) ?_ ?_
  · have h1 : (gcd b M ≐ one) :: Γ ⊢[PRAAx] gcd (u * b) M ≐ one :=
      coprime_mul_left hu.wk Prf.hyp0
    exact (eqb_of_eq h1).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have hne0 : (neg (gcd b M ≐ one)) :: Γ ⊢[PRAAx] neg (gcd b M ≐ one) := Prf.hyp0
    have hne1 : (neg (gcd b M ≐ one)) :: Γ ⊢[PRAAx] neg (gcd (u * b) M ≐ one) :=
      .impI (hne0.wk.impE (Gcd.coprime_divisors Prf.hyp0
        (dvd_of_multiple (mul_comm u b)) (LeanProofs.IPRA.dvd_refl M)))
    exact (eqb_of_ne hne1).eqTrans (eqb_of_ne hne0).eqSymm

/-! ## Section B — Primitive Frobenius packet = `m · C_L(e)` via Ramanujan sums -/

private def unitOrbitHitBody : PTm 2 :=
  let r := var 1
  let L := fstT r
  let e := fstT (sndT r)
  let c := sndT (sndT r)
  unitMask L (var 0) * eqb (rem (var 0 * e) L) c

/-- Partial unit-orbit hit count `∑_{u < k} unitMask L u · [u · e ≡ c (mod L)]`. -/
def unitOrbitHitGen (L k e c : PTm n) : PTm n :=
  ap2 (sumF unitOrbitHitBody) k (pairT L (pairT e c))

ipra_subst unitOrbitHitGen [subst_sumF_app, subst_pairT]

/-- Full unit-orbit hit count over `u < L`. -/
def unitOrbitHit (L e c : PTm n) : PTm n :=
  unitOrbitHitGen L L e c

ipra_subst unitOrbitHit [subst_unitOrbitHitGen]

private theorem unitOrbitHitBody_at (L e c u : PTm n) :
    Γ ⊢[PRAAx] inst2 unitOrbitHitBody u (pairT L (pairT e c)) ≐
      unitMask L u * eqb (rem (u * e) L) c := by
  ipra_eval [unitOrbitHitBody, subst_unitMask, subst_rem, subst_eqb]

private def unitOrbitVecGenBody : PTm 2 :=
  let r := var 1
  let L := fstT r
  let k := fstT (sndT r)
  let e := sndT (sndT r)
  natCode (unitOrbitHitGen L k e (var 0))

/-- Packed partial unit-orbit vector of width `L`. -/
def unitOrbitVecGen (L k e : PTm n) : PTm n :=
  sequence unitOrbitVecGenBody L (pairT L (pairT k e))

ipra_subst unitOrbitVecGen [subst_sequence, subst_pairT]

/-- Full unit-orbit vector `∑_{u < L} unitMask L u · [u · e mod L]` of width `L`. -/
def unitOrbitVec (L e : PTm n) : PTm n :=
  unitOrbitVecGen L L e

ipra_subst unitOrbitVec [subst_unitOrbitVecGen]

private theorem unitOrbitVecGen_at (L k e c : PTm n) (hc : Γ ⊢[PRAAx] lt c L) :
    Γ ⊢[PRAAx] entry (unitOrbitVecGen L k e) c ≐ natCode (unitOrbitHitGen L k e c) := by
  refine (sequence_decode unitOrbitVecGenBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT L (pairT k e)] unitOrbitVecGenBody ≐ _
  simp only [unitOrbitVecGenBody, subst_natCode, subst_unitOrbitHitGen, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_eval [subst_natCode, subst_unitOrbitHitGen]

/-- Coordinate readback of `unitOrbitVec`. -/
theorem unitOrbitVec_at (L e c : PTm n) (hc : Γ ⊢[PRAAx] lt c L) :
    Γ ⊢[PRAAx] entry (unitOrbitVec L e) c ≐ natCode (unitOrbitHit L e c) :=
  unitOrbitVecGen_at L L e c hc

/-- For any `p` coprime to `L`, `frobPacketHit unitMaskBody L p m L e c ≐ m * unitOrbitHit L e c`. -/
theorem unit_frobPacketHit_eq_mul_unitOrbitHit {L p m e c : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hgp : Γ ⊢[PRAAx] gcd p L ≐ one) :
    Γ ⊢[PRAAx] frobPacketHit unitMaskBody L p m L e c ≐ m * unitOrbitHit L e c := by
  have hLp := pos_of_one_le hL
  let pl := pairT (pairT L p) (pairT e c)
  let bodyBI : PTm 3 :=
    let r := var 2
    let L₁ := fstT (fstT r)
    let p₁ := sndT (fstT r)
    let e₁ := fstT (sndT r)
    let c₁ := sndT (sndT r)
    unitMask L₁ (var 0) * eqb (rem (var 0 * e₁ * pw p₁ (var 1)) L₁) c₁
  have hlhs : Γ ⊢[PRAAx] frobPacketHit unitMaskBody L p m L e c ≐
      ap2 (sumF (oB bodyBI)) L (pairT m pl) := by
    unfold frobPacketHit
    refine sum_congr_bounded _ (oB bodyBI) _ _ L ?_
    ipra_enter [hb] using [subst_inst2, subst_pairT, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let b : PTm (n + 1) := var 0
    let Δ := lt b (S L) :: List.map Fm.shift Γ
    have h1 : Δ ⊢[PRAAx]
        inst2 (frobPacketHitBody unitMaskBody) b
          (pairT (pairT (S L) (S p)) (pairT (S m) (pairT (S L) (pairT (S e) (S c))))) ≐
        unitMask (S L) b * frobHitCount (S L) (S p) (S m) b (S e) (S c) := by
      ipra_eval [frobPacketHitBody, unitMaskBody, subst_unitMask, subst_frobHitCount]
    have h2 : Δ ⊢[PRAAx] inst2 (oB bodyBI) b (pairT (S m) (S pl)) ≐
        ap2 (sumF (rowB bodyBI)) (S m) (pairT b (S pl)) := by
      ipra_eval [oB, subst_sumF_app, subst_pairT]
    have h3 : Δ ⊢[PRAAx] ap2 (sumF (rowB bodyBI)) (S m) (pairT b (S pl)) ≐
        unitMask (S L) b * frobHitCount (S L) (S p) (S m) b (S e) (S c) := by
      unfold frobHitCount
      refine (sum_congr_bounded (rowB bodyBI)
        (sndT (var 1) * inst2 (frobHitBody) (var 0) (fstT (var 1)))
        (pairT b (S pl))
        (pairT (pairT (pairT (S L) (S p)) (pairT (pairT b (S e)) (S c))) (unitMask (S L) b))
        (S m) ?_).eqTrans ?_
      · ipra_enter [hi] using [subst_inst2, subst_pairT, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
        let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
        let i : PTm (n + 1 + 1) := var 0
        let Δi := lt i (S2 (S m)) :: List.map Fm.shift Δ
        have hLe : Δi ⊢[PRAAx] inst2 (rowB bodyBI) i (pairT (S2 b) (S2 (S pl))) ≐
            unitMask (S2 (S L)) (S2 b) *
              eqb (rem (S2 b * S2 (S e) * pw (S2 (S p)) i) (S2 (S L))) (S2 (S c)) := by
          simp only [S2, S, pl, subst_pairT, hss]
          ipra_eval [rowB, bodyBI, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
        have hRe : Δi ⊢[PRAAx]
            inst2 (sndT (var 1) * inst2 frobHitBody (var 0) (fstT (var 1))) i
              (pairT (pairT (pairT (S2 (S L)) (S2 (S p))) (pairT (pairT (S2 b) (S2 (S e))) (S2 (S c))))
                (unitMask (S2 (S L)) (S2 b))) ≐
            unitMask (S2 (S L)) (S2 b) *
              eqb (rem (S2 b * S2 (S e) * pw (S2 (S p)) i) (S2 (S L))) (S2 (S c)) := by
          ipra_eval [frobHitBody, subst_inst2, subst_pairT, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
        exact hLe.eqTrans hRe.eqSymm
      · exact sum_mul_left_local frobHitBody (S m)
          (pairT (pairT (S L) (S p)) (pairT (pairT b (S e)) (S c))) (unitMask (S L) b)
    exact h1.eqTrans (h2.eqTrans h3).eqSymm
  have hswap := fubini (Γ := Γ) bodyBI L m pl
  have hconst : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 (pB bodyBI) (var 0) (Syn.shift (pairT L pl)) ≐ Syn.shift (unitOrbitHit L e c)) := by
    ipra_enter [hi] with [hL, hLp, hgp]
      using [subst_inst2, subst_pairT, Gcd.subst_gcd, subst_unitOrbitHitGen, subst_rem, subst_pw_local]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let i : PTm (n + 1) := var 0
    let Δ := lt i (S m) :: List.map Fm.shift Γ
    have hpa : Δ ⊢[PRAAx] inst2 (pB bodyBI) i (pairT (S L) (S pl)) ≐
        ap2 (sumF (colB bodyBI)) (S L) (pairT i (S pl)) := by
      ipra_eval [pB, subst_sumF_app, subst_pairT]
    have hgp' : Δ ⊢[PRAAx] gcd (S p) (S L) ≐ one := by
      simpa only [subst_vec2] using hgp
    have hcop_pi : Δ ⊢[PRAAx] gcd (pw (S p) i) (S L) ≐ one := coprime_pow_left hgp' i
    have hperm : Δ ⊢[PRAAx]
        ap2 (sumF (colB bodyBI)) (S L) (pairT i (S pl)) ≐ unitOrbitHit (S L) (S e) (S c) := by
      unfold unitOrbitHit unitOrbitHitGen
      refine (NaturalAffinePermutation.sum_eq_of_affine
        unitOrbitHitBody (colB bodyBI) (S L) zero (pw (S p) i) _ _ hL hcop_pi ?_).eqSymm
      ipra_enter [hb] with [hL, hcop_pi]
        using [subst_inst2, subst_pairT, subst_unitMask, subst_rem, subst_pw_local, subst_eqb, Gcd.subst_gcd]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
      let b : PTm (n + 1 + 1) := var 0
      let Δb := lt b (S2 (S L)) :: lt (S2 i) (S2 (S m)) :: List.map (Fm.shift ∘ Fm.shift) Γ
      have hL2 : Δb ⊢[PRAAx] le one (S2 (S L)) := hL
      have hcop2 : Δb ⊢[PRAAx] gcd (pw (S2 (S p)) (S2 i)) (S2 (S L)) ≐ one := by
        have hfn : (fun j : Fin 2 => S2 (![pw (S p) i, S L] j)) =
            ![pw (S2 (S p)) (S2 i), S2 (S L)] := by
          funext j; fin_cases j <;> simp [S2]
        have h : Δb ⊢[PRAAx]
            sim₁ (var 0) (var 1) eStepX eStepY (S2 (S L)).succ
              (fun j => S2 (![pw (S p) i, S L] j)) ≐ zero.succ := hcop_pi
        rw [hfn] at h
        exact h
      have h0 : Δb ⊢[PRAAx] rem (zero + pw (S2 (S p)) (S2 i) * b) (S2 (S L)) ≐
          rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L)) := congrAp2 remF (zero_add _) (.eqRefl _)
      have hL_ev : Δb ⊢[PRAAx]
          inst2 (colB bodyBI) b (pairT (S2 i) (S2 (S pl))) ≐
          unitMask (S2 (S L)) b *
            eqb (rem (b * S2 (S e) * pw (S2 (S p)) (S2 i)) (S2 (S L))) (S2 (S c)) := by
        simp only [S2, S, pl, subst_pairT, hss]
        ipra_eval [colB, bodyBI, subst_unitMask, subst_rem, subst_pw_local, subst_eqb]
      have hR_ev : Δb ⊢[PRAAx]
          inst2 unitOrbitHitBody (rem (zero + pw (S2 (S p)) (S2 i) * b) (S2 (S L)))
            (pairT (S2 (S L)) (pairT (S2 (S e)) (S2 (S c)))) ≐
          unitMask (S2 (S L)) (rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L))) *
            eqb (rem (rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L)) * S2 (S e)) (S2 (S L))) (S2 (S c)) :=
        (congrInst2 unitOrbitHitBody h0 (.eqRefl _)).eqTrans
          (unitOrbitHitBody_at _ _ _ (rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L))))
      have hmask : Δb ⊢[PRAAx]
          unitMask (S2 (S L)) (rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L))) ≐
          unitMask (S2 (S L)) b :=
        (Common.congrEqb (Gcd.gcd_rem _ _) (.eqRefl one)).eqTrans
          (unit_preserves_coprime hL2 hcop2)
      have hrem : Δb ⊢[PRAAx]
          rem (rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L)) * S2 (S e)) (S2 (S L)) ≐
          rem (pw (S2 (S p)) (S2 i) * b * S2 (S e)) (S2 (S L)) :=
        Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Δb) (pos_of_one_le hL2)
          (x := rem (pw (S2 (S p)) (S2 i) * b) (S2 (S L))) (y := pw (S2 (S p)) (S2 i) * b)
          (x' := S2 (S e)) (y' := S2 (S e)) (rem_idem (pos_of_one_le hL2)) (.eqRefl _)
      have hcomm : Δb ⊢[PRAAx]
          rem (b * S2 (S e) * pw (S2 (S p)) (S2 i)) (S2 (S L)) ≐
          rem (pw (S2 (S p)) (S2 i) * b * S2 (S e)) (S2 (S L)) :=
        congrAp2 remF (by ipra_ring) (.eqRefl _)
      exact (hR_ev.eqTrans (congrMul hmask (Common.congrEqb (hrem.eqTrans hcomm.eqSymm) (.eqRefl _)))).eqTrans
        (hL_ev.eqSymm)
    exact hpa.eqTrans hperm
  exact hlhs.eqTrans (hswap.eqTrans (SumTactics.sum_const_of (pB bodyBI) m (unitOrbitHit L e c) (pairT L pl) hconst))

/-- For any `p` coprime to `L`, `frobPacketVec unitMaskBody L p m L e ≐ m · unitOrbitVec L e`. -/
theorem unit_frobPacketVec_eq_scale_unitOrbitVec {L p m e : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hgp : Γ ⊢[PRAAx] gcd p L ≐ one) :
    Γ ⊢[PRAAx] frobPacketVec unitMaskBody L p m L e ≐
      rationalScale L (natCode m) (unitOrbitVec L e) := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hL, hgp]
    using [subst_frobPacketVec, subst_rationalScale, subst_natCode, subst_unitOrbitVecGen, Gcd.subst_gcd]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S L) :: List.map Fm.shift Γ
  have hgp' : Δ ⊢[PRAAx] gcd (S p) (S L) ≐ one := by
    simpa only [subst_vec2] using hgp
  have h1 := frobPacketVec_at unitMaskBody (S L) (S p) (S m) (S L) (S e) c hc
  have h2 := unit_frobPacketHit_eq_mul_unitOrbitHit (m := S m) (e := S e) (c := c) hL hgp'
  have h3 := (rational_scale_at (S L) (natCode (S m)) (unitOrbitVec (S L) (S e)) c hc).eqTrans
    (multiply_congr (.eqRefl _) (unitOrbitVec_at (S L) (S e) c hc))
  exact h1.eqTrans ((natCode_congr h2).eqTrans
    ((RationalSignedInteger.natCode_multiply (S m) _).eqSymm.eqTrans h3.eqSymm))

/-- `unitOrbitVec L e` is unit-invariant modulo `L`. -/
theorem unitOrbitVec_unitInvariant {L e : PTm n} (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] rationalUnitInvariant L (unitOrbitVec L e) := by
  have hvec : Γ ⊢[PRAAx] frobPacketVec unitMaskBody L one one L e ≐ unitOrbitVec L e := by
    refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hc] with [hL] using [subst_frobPacketVec, subst_unitOrbitVecGen]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let c : PTm (n + 1) := var 0
    have h1 := frobPacketVec_at unitMaskBody (S L) one one (S L) (S e) c hc
    have h2 := unit_frobPacketHit_eq_mul_unitOrbitHit (L := S L) (p := one) (m := one)
      (e := S e) (c := c) hL (gcd_comm_one (pos_of_one_le (le_refl one)) (DiophantineNumberTheory.Coprime.coprime_one (S L)))
    exact h1.eqTrans ((natCode_congr (h2.eqTrans (one_mul _))).eqTrans
      (unitOrbitVec_at (S L) (S e) c hc).eqSymm)
  have hinv := frobPacketVec_unitInvariant unitMaskBody L one one L e hL (unitMask_unitInvariant L hL)
  unfold rationalUnitInvariant at hinv ⊢
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let u : PTm (n + 2) := var 0
  let c : PTm (n + 2) := Syn.shift (var 0)
  let L2 : PTm (n + 2) := Syn.shift (Syn.shift L)
  let e2 : PTm (n + 2) := Syn.shift (Syn.shift e)
  let Δ2 : List (Fm PTm (n + 2)) :=
    (gcd u L2 ≐ one) :: lt u L2 :: (lt (var 0) (Syn.shift L)).shift :: ((Γ.map Fm.shift).map Fm.shift)
  have hu_lt : Δ2 ⊢[PRAAx] lt u L2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have hcop : Δ2 ⊢[PRAAx] gcd u L2 ≐ one := Prf.hyp0
  have hinv_c : (lt (var 0) (Syn.shift L) :: Γ.map Fm.shift) ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift (Syn.shift L)) ⟶
        gcd (var 0) (Syn.shift (Syn.shift L)) ≐ one ⟶
        RationalArgmin.rationalEq
          (entry (Syn.shift (Syn.shift (frobPacketVec unitMaskBody L one one L e)))
            (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift L))))
          (entry (Syn.shift (Syn.shift (frobPacketVec unitMaskBody L one one L e)))
            (Syn.shift (var 0)))) :=
    hinv.allOpen.wk.impE Prf.hyp0
  have hinv' : Δ2 ⊢[PRAAx]
      RationalArgmin.rationalEq
        (entry (Syn.shift (Syn.shift (frobPacketVec unitMaskBody L one one L e))) (rem (u * c) L2))
        (entry (Syn.shift (Syn.shift (frobPacketVec unitMaskBody L one one L e))) c) :=
    (hinv_c.allOpen.wk.wk.impE hu_lt).impE hcop
  have hvec2 : Δ2 ⊢[PRAAx]
      Syn.shift (Syn.shift (frobPacketVec unitMaskBody L one one L e)) ≐
      Syn.shift (Syn.shift (unitOrbitVec L e)) :=
    hvec.shift.shift.wk.wk.wk
  exact RationalDivision.rationalEq_trans
    (rationalEq_of_eq (entry_congr hvec2.eqSymm (.eqRefl _)))
    (RationalDivision.rationalEq_trans hinv'
      (rationalEq_of_eq (entry_congr hvec2 (.eqRefl _))))

private theorem unitOrbitVecGen_zero (L e : PTm n) :
    Γ ⊢[PRAAx] unitOrbitVecGen L zero e ≐ rationalZero L := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_unitOrbitVecGen, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  exact (unitOrbitVecGen_at (S L) zero (S e) c hc).eqTrans
    ((natCode_congr (sum_zero _ _)).eqTrans (rational_zero_at (S L) c hc).eqSymm)

private theorem unitOrbitVecGen_succ (L k e : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] unitOrbitVecGen L (succ k) e ≐
      rationalAdd L (unitOrbitVecGen L k e)
        (rationalScale L (natCode (unitMask L k)) (rationalBasis L (rem (k * e) L))) := by
  refine packed_vectors_eq_of_entries L _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hL]
    using [subst_unitOrbitVecGen, subst_rationalAdd, subst_rationalScale, subst_natCode,
      subst_unitMask, subst_rationalBasis, subst_rem]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S L) :: List.map Fm.shift Γ
  have hL_ev := unitOrbitVecGen_at (S L) (succ (S k)) (S e) c hc
  have hstep : Δ ⊢[PRAAx]
      unitOrbitHitGen (S L) (succ (S k)) (S e) c ≐
      unitOrbitHitGen (S L) (S k) (S e) c + unitMask (S L) (S k) * eqb (rem (S k * S e) (S L)) c :=
    (sum_succ' unitOrbitHitBody (S k) _).eqTrans (congrAdd (.eqRefl _) (unitOrbitHitBody_at _ _ _ _))
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (S k * S e) (S L)) (S L) := (div_mod_at (pos_of_one_le hL)).andE₂
  have hbasis : Δ ⊢[PRAAx]
      entry (rationalBasis (S L) (rem (S k * S e) (S L))) c ≐
      natCode (eqb (rem (S k * S e) (S L)) c) :=
    (rational_basis_at (S L) (rem (S k * S e) (S L)) c hc).eqTrans
      (natCode_congr (eqb_symm c (rem (S k * S e) (S L))))
  have hterm : Δ ⊢[PRAAx]
      entry (rationalScale (S L) (natCode (unitMask (S L) (S k)))
        (rationalBasis (S L) (rem (S k * S e) (S L)))) c ≐
      natCode (unitMask (S L) (S k) * eqb (rem (S k * S e) (S L)) c) :=
    (rational_scale_at (S L) _ _ c hc).eqTrans
      ((multiply_congr (.eqRefl _) hbasis).eqTrans
        (RationalSignedInteger.natCode_multiply _ _))
  have hR := (rational_add_at (S L) _ _ c hc).eqTrans
    (add_congr (unitOrbitVecGen_at (S L) (S k) (S e) c hc) hterm)
  exact hL_ev.eqTrans ((natCode_congr hstep).eqTrans
    ((RationalSignedInteger.natCode_add _ _).eqSymm.eqTrans hR.eqSymm))

private theorem unitOrbitVecGen_proj_zero {L K k e : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (unitOrbitVecGen L k e))) zero ≐
      normalize (ZT.ofNat (ap2 (sumF totBody) k L * phi (L * K)) * signed L e) (phi L * (L * K)) := by
  have hLK : Γ ⊢[PRAAx] le one (L * K) := positive_product hL hK
  have hphiL : Γ ⊢[PRAAx] le one (phi L) := Common.one_le_of_pos (Order.phi_pos (pos_of_one_le hL))
  have hD : Γ ⊢[PRAAx] le one (phi L * (L * K)) := positive_product hphiL hLK
  ipra_induct k using [subst_entry, subst_rationalProduct, subst_cyclicTensor,
    subst_rationalProjector, subst_embedVector, subst_unitOrbitVecGen,
    subst_normalize, ZT.subst_mul, ZT.subst_ofNat, subst_sumF_app, subst_signed]
  · have h1 : Γ ⊢[PRAAx]
        entry (rationalProduct (cyclicTensor (L * K)) (L * K)
          (rationalProjector (L * K)) (embedVector L K (unitOrbitVecGen L zero e))) zero ≐
        natCode zero := by
      have hc : Γ ⊢[PRAAx]
          rationalProduct (cyclicTensor (L * K)) (L * K)
            (rationalProjector (L * K)) (embedVector L K (unitOrbitVecGen L zero e)) ≐
          rationalZero (L * K) := by
        have h0 : Γ ⊢[PRAAx] embedVector L K (unitOrbitVecGen L zero e) ≐ rationalZero (L * K) := by
          have hs : Γ ⊢[PRAAx] embedVector L K (unitOrbitVecGen L zero e) ≐
              embedVector L K (rationalZero L) := by
            ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
              with [.eqRefl L, .eqRefl K, unitOrbitVecGen_zero L e] using [subst_embedVector]
          exact hs.eqTrans (embedVector_zero L K)
        have hp : Γ ⊢[PRAAx]
            rationalProduct (cyclicTensor (L * K)) (L * K)
              (rationalProjector (L * K)) (embedVector L K (unitOrbitVecGen L zero e)) ≐
            rationalProduct (cyclicTensor (L * K)) (L * K)
              (rationalProjector (L * K)) (rationalZero (L * K)) := by
          ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
            with [.eqRefl (L * K), .eqRefl _, h0] using [subst_rationalProduct, subst_cyclicTensor]
        exact hp.eqTrans (rational_product_zero_right _ _ _)
      exact (entry_congr hc (.eqRefl zero)).eqTrans (rational_zero_at (L * K) zero hLK)
    have hnorm0 : Γ ⊢[PRAAx]
        normalize (ZT.ofNat (ap2 (sumF totBody) zero L * phi (L * K)) * signed L e) (phi L * (L * K)) ≐
        natCode zero :=
      wellFormed_eq_of_represents hD (le_refl one)
        (normalize_well_formed _ _ hD) (normalize_well_formed _ _ (le_refl one))
        (normalize_preserves_value _ _ hD) (natCode_represents zero)
        (by
          apply ZT.derive
          simp only [ZT.toZ_mul, ZT.toZ_ofNat]
          rw [natEq ((congrMul (sum_zero totBody L) (.eqRefl _)).eqTrans (zero_mul _))]
          simp only [Q.mk_zero, map_zero]
          ring)
    exact h1.eqTrans hnorm0.eqSymm
  · ipra_step [ih] with [hL, hK, hLK, hphiL, hD]
      using [subst_entry, subst_rationalProduct, subst_cyclicTensor,
        subst_rationalProjector, subst_embedVector, subst_unitOrbitVecGen,
        subst_normalize, ZT.subst_mul, ZT.subst_ofNat, subst_sumF_app, subst_signed]
    ipra_scope k sh Δ shifting [L]
    let K' := sh K; let e' := sh e; let LK := L' * K'
    have hadd : Δ ⊢[PRAAx]
        entry (rationalProduct (cyclicTensor LK) LK
          (rationalProjector LK) (embedVector L' K' (unitOrbitVecGen L' (succ k) e'))) zero ≐
        add
          (entry (rationalProduct (cyclicTensor LK) LK
            (rationalProjector LK) (embedVector L' K' (unitOrbitVecGen L' k e'))) zero)
          (multiply (natCode (unitMask L' k))
            (entry (rationalProduct (cyclicTensor LK) LK
              (rationalProjector LK) (embedVector L' K' (rationalBasis L' (rem (k * e') L')))) zero)) := by
      have hemb : Δ ⊢[PRAAx]
          embedVector L' K' (unitOrbitVecGen L' (succ k) e') ≐
          rationalAdd LK
            (embedVector L' K' (unitOrbitVecGen L' k e'))
            (rationalScale LK (natCode (unitMask L' k))
              (embedVector L' K' (rationalBasis L' (rem (k * e') L')))) := by
        have hc : Δ ⊢[PRAAx]
            embedVector L' K' (unitOrbitVecGen L' (succ k) e') ≐
            embedVector L' K' (rationalAdd L' (unitOrbitVecGen L' k e')
              (rationalScale L' (natCode (unitMask L' k))
                (rationalBasis L' (rem (k * e') L')))) := by
          ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
            with [.eqRefl L', .eqRefl K', unitOrbitVecGen_succ L' k e' hL]
            using [subst_embedVector]
        refine hc.eqTrans ((embedVector_add L' K' _ _ hK).eqTrans ?_)
        ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl LK, .eqRefl _, embedVector_scale L' K' (natCode (unitMask L' k)) _ hK]
          using [subst_rationalAdd]
      have hprod : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor LK) LK (rationalProjector LK)
            (embedVector L' K' (unitOrbitVecGen L' (succ k) e')) ≐
          rationalAdd LK
            (rationalProduct (cyclicTensor LK) LK (rationalProjector LK)
              (embedVector L' K' (unitOrbitVecGen L' k e')))
            (rationalScale LK (natCode (unitMask L' k))
              (rationalProduct (cyclicTensor LK) LK (rationalProjector LK)
                (embedVector L' K' (rationalBasis L' (rem (k * e') L'))))) := by
        have hc : Δ ⊢[PRAAx]
            rationalProduct (cyclicTensor LK) LK (rationalProjector LK)
              (embedVector L' K' (unitOrbitVecGen L' (succ k) e')) ≐
            rationalProduct (cyclicTensor LK) LK (rationalProjector LK)
              (rationalAdd LK
                (embedVector L' K' (unitOrbitVecGen L' k e'))
                (rationalScale LK (natCode (unitMask L' k))
                  (embedVector L' K' (rationalBasis L' (rem (k * e') L'))))) := by
          ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
            with [.eqRefl LK, .eqRefl _, hemb] using [subst_rationalProduct, subst_cyclicTensor]
        refine hc.eqTrans ((rational_product_add_right _ _ _ _ _).eqTrans ?_)
        ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl LK, .eqRefl _, cyclic_product_scale_right LK _ _ _]
          using [subst_rationalAdd]
      exact (entry_congr hprod (.eqRefl zero)).eqTrans
        ((rational_add_at LK _ _ zero hLK).eqTrans
          (add_congr (.eqRefl _) (rational_scale_at LK _ _ zero hLK)))
    have hrem_lt : Δ ⊢[PRAAx] lt (rem (k * e') L') L' := (div_mod_at (pos_of_one_le hL)).andE₂
    have hterm_eq : Δ ⊢[PRAAx]
        multiply (natCode (unitMask L' k))
          (entry (rationalProduct (cyclicTensor LK) LK
            (rationalProjector LK) (embedVector L' K' (rationalBasis L' (rem (k * e') L')))) zero) ≐
        normalize (ZT.ofNat (unitMask L' k * phi LK) * signed L' e') (phi L' * LK) := by
      have hbas := projector_embedded_basis_zero hL hK hrem_lt
      refine (multiply_congr (.eqRefl _) hbas).eqTrans ?_
      refine .orE (eq_or_ne (gcd k L') one) ?_ ?_
      · let Δ1 := (gcd k L' ≐ one) :: Δ
        have hmk : Δ1 ⊢[PRAAx] unitMask L' k ≐ one := eqb_of_eq Prf.hyp0
        have hsig := signed_embed_unit_mul (L := L') (K := K') (u := k) (e := e') hL.wk hK.wk Prf.hyp0
        exact wellFormed_eq_of_represents (positive_product (le_refl one) hLK.wk) hD.wk
          (multiply_guard _ _) (normalize_well_formed _ _ hD.wk)
          (represents_multiply _ _ _ _ _ _ (natCode_represents _) (normalize_preserves_value _ _ hLK.wk))
          (normalize_preserves_value _ _ hD.wk)
          (by
            apply ZT.derive
            have he := ZT.toZ_eq hsig
            simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at he ⊢
            rw [natEq hmk]
            simp only [Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
            simp only [_root_.zero_add, _root_.one_mul]
            have hswap : ∀ {R : Type _} [CommRing R] (a b c d e f : R),
                a * b = c * d → b * (a * (e * f)) = c * d * (e * f) := by
              intro R _ a b c d e f h; linear_combination (e * f) * h
            exact hswap _ _ _ _ _ _ he)
      · let Δ0 := neg (gcd k L' ≐ one) :: Δ
        have hmk : Δ0 ⊢[PRAAx] unitMask L' k ≐ zero := eqb_of_ne Prf.hyp0
        exact wellFormed_eq_of_represents (positive_product (le_refl one) hLK.wk) hD.wk
          (multiply_guard _ _) (normalize_well_formed _ _ hD.wk)
          (represents_multiply _ _ _ _ _ _ (natCode_represents _) (normalize_preserves_value _ _ hLK.wk))
          (normalize_preserves_value _ _ hD.wk)
          (by
            apply ZT.derive
            simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
            rw [natEq hmk]
            simp only [Q.mk_zero, map_zero]
            ring)
    have hstep_tot : Δ ⊢[PRAAx]
        ap2 (sumF totBody) (succ k) L' ≐ ap2 (sumF totBody) k L' + unitMask L' k := by
      have h1 := sum_succ' (Γ := Δ) totBody k L'
      rw [inst2_tot] at h1
      exact h1
    refine hadd.eqTrans ((add_congr ih hterm_eq).eqTrans ?_)
    exact wellFormed_eq_of_represents (positive_product hD hD) hD
      (add_guard _ _) (normalize_well_formed _ _ hD)
      (represents_add _ _ _ _ _ _ (normalize_preserves_value _ _ hD) (normalize_preserves_value _ _ hD))
      (normalize_preserves_value _ _ hD)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_mul, map_mul]
        have htot := natEq hstep_tot
        simp only [Q.mk_add, map_add] at htot
        have hzt_eq : ZT.toZ Δ (InductTactics.ztShift (signed L e)) = ZT.toZ Δ (signed L' e') :=
          congrArg (ZT.toZ Δ) (by rw [InductTactics.ztShift, subst_signed]; rfl)
        rw [hzt_eq]
        dsimp only [Δ, k, phi, L', K', LK, e', sh, Syn.shift] at htot ⊢
        rw [htot]
        ring)

/-- Exact Ramanujan-sum projection of the unit-orbit vector modulo `E_{L*K}`:
`E_{L*K} * embedVector L K (unitOrbitVec L e) ≐ signed L e · E_{L*K}`. -/
theorem unitOrbitVec_mul_projector {L K e : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (unitOrbitVec L e)) ≐
      rationalScale (L * K) (integerCode (signed L e)) (rationalProjector (L * K)) := by
  have hLK : Γ ⊢[PRAAx] le one (L * K) := positive_product hL hK
  have hphiL : Γ ⊢[PRAAx] le one (phi L) := Common.one_le_of_pos (Order.phi_pos (pos_of_one_le hL))
  have hD : Γ ⊢[PRAAx] le one (phi L * (L * K)) := positive_product hphiL hLK
  have hnum := unitOrbitVecGen_proj_zero (k := L) (e := e) hL hK
  have hscale0 : Γ ⊢[PRAAx]
      entry (rationalScale (L * K) (integerCode (signed L e)) (rationalProjector (L * K))) zero ≐
      normalize (ZT.ofNat (phi (L * K)) * signed L e) (L * K) := by
    refine (rational_scale_at (L * K) (integerCode (signed L e)) (rationalProjector (L * K)) zero hLK).eqTrans ?_
    refine (multiply_congr (normalize_one (signed L e)).eqSymm (rationalProjector_zero hLK)).eqTrans ?_
    exact wellFormed_eq_of_represents (positive_product (le_refl one) hLK) hLK
      (multiply_guard _ _) (normalize_well_formed _ _ hLK)
      (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ (le_refl one))
        (normalize_preserves_value _ _ hLK))
      (normalize_preserves_value _ _ hLK)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_succ, Q.mk_zero, map_mul, map_add, map_one, map_zero]
        ring)
  have hmatch0 : Γ ⊢[PRAAx]
      entry (rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (unitOrbitVec L e))) zero ≐
      entry (rationalScale (L * K) (integerCode (signed L e)) (rationalProjector (L * K))) zero :=
    hnum.eqTrans ((wellFormed_eq_of_represents hD hLK
      (normalize_well_formed _ _ hD) (normalize_well_formed _ _ hLK)
      (normalize_preserves_value _ _ hD) (normalize_preserves_value _ _ hLK)
      (by
        apply ZT.derive
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
        change Groth.ι (Q.mk Γ (phi L)) * Groth.ι (Q.mk Γ (phi (L * K))) * ZT.toZ Γ (signed L e) *
            (Groth.ι (Q.mk Γ L) * Groth.ι (Q.mk Γ K)) = _
        ring)).eqTrans hscale0.eqSymm)
  have hread : Γ ⊢[PRAAx] projectorReadout (L * K) (embedVector L K (unitOrbitVec L e)) ≐
      integerCode (signed L e) := by
    unfold projectorReadout
    have hcomm : Γ ⊢[PRAAx]
        entry (rationalProduct (cyclicTensor (L * K)) (L * K)
          (embedVector L K (unitOrbitVec L e)) (rationalProjector (L * K))) zero ≐
        entry (rationalProduct (cyclicTensor (L * K)) (L * K)
          (rationalProjector (L * K)) (embedVector L K (unitOrbitVec L e))) zero :=
      entry_congr (cyclic_product_comm (L * K) (embedVector L K (unitOrbitVec L e)) (rationalProjector (L * K)))
        (.eqRefl zero)
    have hrec_id : Γ ⊢[PRAAx] RationalArithmetic.recode (integerCode (signed L e)) ≐
        integerCode (signed L e) := by
      have h1 : Γ ⊢[PRAAx] RationalArithmetic.recode (integerCode (signed L e)) ≐
          RationalArithmetic.recode (normalize (signed L e) one) := by
        ipra_congr (RationalArithmetic.recode (var 0) : PTm 1) with [(normalize_one (signed L e)).eqSymm]
          using [RationalArithmetic.subst_recode]
      exact h1.eqTrans ((Analysis.RationalNormalForm.normalize_idempotent (signed L e) one (le_refl one)).eqTrans
        (normalize_one (signed L e)))
    exact (divide_congr (hcomm.eqTrans hmatch0) (.eqRefl _)).eqTrans
      ((projectorReadout_of_scale (α := integerCode (signed L e)) hLK).eqTrans hrec_id)
  refine (embedVector_unitInvariant_readout hL hK (unitOrbitVec_unitInvariant hL)).eqTrans ?_
  ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (L * K), hread, .eqRefl _] using [subst_rationalScale]

/-- Exact Ramanujan-sum projection of the primitive Frobenius packet vector modulo `E_{L*K}`:
`E_{L*K} * embedVector L K (frobPacketVec unitMaskBody L p m L e) ≐ (m · signed L e) · E_{L*K}`. -/
theorem unit_frobPacketVec_mul_projector {L K p m e : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hK : Γ ⊢[PRAAx] le one K)
    (hgp : Γ ⊢[PRAAx] gcd p L ≐ one) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (frobPacketVec unitMaskBody L p m L e)) ≐
      rationalScale (L * K) (multiply (natCode m) (integerCode (signed L e)))
        (rationalProjector (L * K)) := by
  have hemb : Γ ⊢[PRAAx] embedVector L K (frobPacketVec unitMaskBody L p m L e) ≐
      rationalScale (L * K) (natCode m) (embedVector L K (unitOrbitVec L e)) := by
    have hc : Γ ⊢[PRAAx] embedVector L K (frobPacketVec unitMaskBody L p m L e) ≐
        embedVector L K (rationalScale L (natCode m) (unitOrbitVec L e)) := by
      ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L, .eqRefl K, unit_frobPacketVec_eq_scale_unitOrbitVec hL hgp]
        using [subst_embedVector]
    exact hc.eqTrans (embedVector_scale L K (natCode m) _ hK)
  have h1 : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (L * K)) (L * K)
        (rationalProjector (L * K)) (embedVector L K (frobPacketVec unitMaskBody L p m L e)) ≐
      rationalScale (L * K) (natCode m)
        (rationalProduct (cyclicTensor (L * K)) (L * K)
          (rationalProjector (L * K)) (embedVector L K (unitOrbitVec L e))) := by
    have hc : Γ ⊢[PRAAx]
        rationalProduct (cyclicTensor (L * K)) (L * K)
          (rationalProjector (L * K)) (embedVector L K (frobPacketVec unitMaskBody L p m L e)) ≐
        rationalProduct (cyclicTensor (L * K)) (L * K)
          (rationalProjector (L * K))
          (rationalScale (L * K) (natCode m) (embedVector L K (unitOrbitVec L e))) := by
      ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl (L * K), .eqRefl _, hemb] using [subst_rationalProduct, subst_cyclicTensor]
    exact hc.eqTrans (cyclic_product_scale_right (L * K) (natCode m) _ _)
  have h2 : Γ ⊢[PRAAx]
      rationalScale (L * K) (natCode m)
        (rationalProduct (cyclicTensor (L * K)) (L * K)
          (rationalProjector (L * K)) (embedVector L K (unitOrbitVec L e))) ≐
      rationalScale (L * K) (natCode m)
        (rationalScale (L * K) (integerCode (signed L e)) (rationalProjector (L * K))) := by
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (L * K), .eqRefl _, unitOrbitVec_mul_projector hL hK]
      using [subst_rationalScale]
  exact h1.eqTrans (h2.eqTrans (rationalScale_mul_any (L * K) (natCode m) (integerCode (signed L e)) _))

/-! ## Section C — Multi-factor embedded Frobenius pairing products and weighted sums modulo `E_L` -/

/-- Embedded Frobenius pairing factor extracted from `r = inst2 F i x`, packed as
`pairT (pairT M_i K_i) (pairT m_i (pairT b_i b'_i))`. -/
def frobFactorEmbedding (F : PTm 2) (p i x : PTm n) : PTm n :=
  let r := inst2 F i x
  let M := fstT (fstT r)
  let K := sndT (fstT r)
  let m := fstT (sndT r)
  let b := fstT (sndT (sndT r))
  let b' := sndT (sndT (sndT r))
  embedVector M K (frobPairingAvg M p m b b')

ipra_subst frobFactorEmbedding [subst_embedVector, subst_frobPairingAvg, subst_inst2]

/-- Scalar Frobenius orbit match count extracted from `r = inst2 F i x`. -/
def frobFactorMatch (F : PTm 2) (p i x : PTm n) : PTm n :=
  let r := inst2 F i x
  let M := fstT (fstT r)
  let m := fstT (sndT r)
  let b := fstT (sndT (sndT r))
  let b' := sndT (sndT (sndT r))
  frobMatchCount M p m b b'

ipra_subst frobFactorMatch [subst_frobMatchCount, subst_inst2]

private def frobFactorMatchBody (F : PTm 2) : PTm 2 :=
  frobFactorMatch F (fstT (var 1)) (var 0) (sndT (var 1))

private theorem frobFactorMatchBody_at (F : PTm 2) (p i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (frobFactorMatchBody F) i (pairT p x) ≐ frobFactorMatch F p i x := by
  ipra_eval [frobFactorMatchBody, subst_frobFactorMatch]

/-- Validity of a length-`s` tuple of Frobenius pairing factors relative to common period `L`. -/
def frobFactorTupleValid (F : PTm 2) (L p s x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let r := inst2 F (var 0) (Syn.shift x)
    let M := fstT (fstT r)
    let K := sndT (fstT r)
    let m := fstT (sndT r)
    le one M ⋏ le one K ⋏ (M * K ≐ Syn.shift L) ⋏ le one m ⋏
      (rem (pw (Syn.shift p) m) M ≐ one))

theorem subst_frobFactorTupleValid {k r : ℕ} (σ : Fin k → PTm r)
    (F : PTm 2) (L p s x : PTm k) :
    (frobFactorTupleValid F L p s x).subst σ =
      frobFactorTupleValid F (Syn.subst σ L) (Syn.subst σ p) (Syn.subst σ s) (Syn.subst σ x) := by
  simp only [frobFactorTupleValid, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_le, subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul, subst_rem,
    subst_pw_local, subst_one_local, Syn.subst_var, Syn.up_zero, Syn.up_succ,
    Syn.subst_shift, Syn.shift_subst]

private theorem frobFactorTupleValid_at {F : PTm 2} {L p s i x : PTm n}
    (hval : Γ ⊢[PRAAx] frobFactorTupleValid F L p s x) (hi : Γ ⊢[PRAAx] lt i s) :
    let r := inst2 F i x
    let M := fstT (fstT r)
    let K := sndT (fstT r)
    let m := fstT (sndT r)
    Γ ⊢[PRAAx] le one M ⋏ le one K ⋏ (M * K ≐ L) ⋏ le one m ⋏ (rem (pw p m) M ≐ one) := by
  unfold frobFactorTupleValid at hval
  have h1 := hval.allE i
  have h2 : Γ ⊢[PRAAx] lt i s ⟶
      let r := inst2 F i x
      let M := fstT (fstT r)
      let K := sndT (fstT r)
      let m := fstT (sndT r)
      le one M ⋏ le one K ⋏ (M * K ≐ L) ⋏ le one m ⋏ (rem (pw p m) M ≐ one) := by
    simpa only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_le,
      subst_inst2, subst_fstT, subst_sndT, PTm.subst_mul, subst_rem,
      subst_pw_local, subst_one_local, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h1
  exact h2.impE hi

private def multiFrobProdBase : PTm 1 := rationalBasis (fstT (var 0)) zero

private def multiFrobProdStep (F : PTm 2) : PTm 3 :=
  let L := fstT (var 2)
  let p := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  rationalProduct (cyclicTensor L) L (var 1) (frobFactorEmbedding F p (var 0) x)

/-- Iterated cyclic product of the first `s` embedded Frobenius pairing averages at period `L`. -/
def multiFrobPairingProd (F : PTm 2) (L p s x : PTm n) : PTm n :=
  ap2 (rec2 multiFrobProdBase (multiFrobProdStep F)) s (pairT L (pairT p x))

ipra_subst multiFrobPairingProd [subst_ap2, subst_pairT]

/-- Product of the first `s` scalar Frobenius orbit match counts. -/
def multiFrobMatchProd (F : PTm 2) (p s x : PTm n) : PTm n :=
  ap2 (prodF (frobFactorMatchBody F)) s (pairT p x)

ipra_subst multiFrobMatchProd [subst_prodF_app, subst_pairT]

/-- Base case `s = 0`: `multiFrobPairingProd F L p zero x ≐ rationalBasis L zero`. -/
theorem multiFrobPairingProd_zero (F : PTm 2) (L p x : PTm n) :
    Γ ⊢[PRAAx] multiFrobPairingProd F L p zero x ≐ rationalBasis L zero := by
  unfold multiFrobPairingProd
  refine (rec2_zero multiFrobProdBase (multiFrobProdStep F) (pairT L (pairT p x))).eqTrans ?_
  ipra_eval [multiFrobProdBase, subst_rationalBasis]

/-- Step case `s + 1`: multiplies by `frobFactorEmbedding F p s x`. -/
theorem multiFrobPairingProd_succ (F : PTm 2) (L p s x : PTm n) :
    Γ ⊢[PRAAx] multiFrobPairingProd F L p (succ s) x ≐
      rationalProduct (cyclicTensor L) L (multiFrobPairingProd F L p s x)
        (frobFactorEmbedding F p s x) := by
  unfold multiFrobPairingProd
  refine (rec2_succ multiFrobProdBase (multiFrobProdStep F) s (pairT L (pairT p x))).eqTrans ?_
  simp only [multiFrobProdStep, subst_rationalProduct, subst_cyclicTensor,
    subst_frobFactorEmbedding, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hL : Γ ⊢[PRAAx] fstT (pairT L (pairT p x)) ≐ L := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (sndT (pairT L (pairT p x))) ≐ p :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT (sndT (pairT L (pairT p x))) ≐ x :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1)
    (frobFactorEmbedding F (var 2) (var 3) (var 4)) : PTm 5)
    with [hL, .eqRefl _, hp, .eqRefl s, hx]
    using [subst_rationalProduct, subst_cyclicTensor, subst_frobFactorEmbedding]

/-- Exact projection of any prefix `k ≤ s` of a multi-factor embedded Frobenius pairing product
modulo `E_L`. Keeping `hval` in `Γ` makes the induction formula quantifier-free. -/
private theorem multiFrobPairingProd_mul_projector_prefix (F : PTm 2) (L p s k x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hval : Γ ⊢[PRAAx] frobFactorTupleValid F L p s x) :
    Γ ⊢[PRAAx] le k s ⟶
      rationalProduct (cyclicTensor L) L
        (rationalProjector L) (multiFrobPairingProd F L p k x) ≐
      rationalScale L (natCode (multiFrobMatchProd F p k x)) (rationalProjector L) := by
  ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_rationalProduct,
    subst_cyclicTensor, subst_rationalProjector, subst_multiFrobPairingProd,
    subst_rationalScale, subst_natCode, subst_multiFrobMatchProd,
    Syn.subst_shift, Syn.shift_subst]
  · refine .impI ?_
    have h1 : (le zero s :: Γ) ⊢[PRAAx]
        rationalProduct (cyclicTensor L) L (rationalProjector L) (multiFrobPairingProd F L p zero x) ≐
        rationalProduct (cyclicTensor L) L (rationalProjector L) (rationalBasis L zero) := by
      ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L, .eqRefl _, multiFrobPairingProd_zero F L p x]
        using [subst_rationalProduct, subst_cyclicTensor]
    have h2 := projector_mul_basis_zero (hL.wk : (le zero s :: Γ) ⊢[PRAAx] le one L)
    have h3 : (le zero s :: Γ) ⊢[PRAAx] multiFrobMatchProd F p zero x ≐ one := prod_zero _ _
    have h4 : (le zero s :: Γ) ⊢[PRAAx]
        rationalScale L (natCode (multiFrobMatchProd F p zero x)) (rationalProjector L) ≐
        rationalScale L (natCode one) (rationalProjector L) := by
      ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
        with [.eqRefl L, h3, .eqRefl _] using [subst_rationalScale, subst_natCode]
    exact h1.eqTrans (h2.eqTrans ((rationalScale_one_projector L hL.wk).eqSymm.eqTrans h4.eqSymm))
  · ipra_step [ih] with [hL, hval]
      using [Fm.subst_imp, subst_le, subst_rationalProduct, subst_cyclicTensor,
        subst_rationalProjector, subst_multiFrobPairingProd, subst_rationalScale,
        subst_natCode, subst_multiFrobMatchProd, subst_frobFactorTupleValid]
    ipra_scope k sh Δ0 shifting [L]
    refine .impI ?_
    let p' := sh p; let s' := sh s; let x' := sh x
    let Δ := le (succ k) s' :: Δ0
    have hlt_k : Δ ⊢[PRAAx] lt k s' := Prf.hyp0
    have hle_k : Δ ⊢[PRAAx] le k s' := le_trans (le_succ_local k) hlt_k
    have hL' : Δ ⊢[PRAAx] le one L' := Prf.wk (ψ := le (succ k) s') hL
    have hval' : Δ ⊢[PRAAx] frobFactorTupleValid F L' p' s' x' := Prf.wk (ψ := le (succ k) s') hval
    have hih' : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L')
          (multiFrobPairingProd F L' p' k x') ≐
        rationalScale L' (natCode (multiFrobMatchProd F p' k x')) (rationalProjector L') :=
      (Prf.wk (ψ := le (succ k) s') ih).impE hle_k
    have hfac := frobFactorTupleValid_at hval' hlt_k
    let r := inst2 F k x'
    let Mi := fstT (fstT r); let Ki := sndT (fstT r); let mi := fstT (sndT r)
    let bi := fstT (sndT (sndT r)); let b'i := sndT (sndT (sndT r))
    have hMi : Δ ⊢[PRAAx] le one Mi := hfac.andE₁
    have hKi : Δ ⊢[PRAAx] le one Ki := hfac.andE₂.andE₁
    have hMK : Δ ⊢[PRAAx] Mi * Ki ≐ L' := hfac.andE₂.andE₂.andE₁
    have hmi : Δ ⊢[PRAAx] le one mi := hfac.andE₂.andE₂.andE₂.andE₁
    have hpm : Δ ⊢[PRAAx] rem (pw p' mi) Mi ≐ one := hfac.andE₂.andE₂.andE₂.andE₂
    have hstep_fac : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L') (frobFactorEmbedding F p' k x') ≐
        rationalScale L' (natCode (frobFactorMatch F p' k x')) (rationalProjector L') := by
      have h0 := frobPairingAvg_mul_projector (M := Mi) (K := Ki) (p := p') (m := mi)
        (b := bi) (b' := b'i) hMi hKi hmi hpm
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor (Mi * Ki)) (Mi * Ki)
            (rationalProjector (Mi * Ki)) (embedVector Mi Ki (frobPairingAvg Mi p' mi bi b'i)) ≐
          rationalProduct (cyclicTensor L') L'
            (rationalProjector L') (frobFactorEmbedding F p' k x') := by
        unfold frobFactorEmbedding
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (rationalProjector (var 0)) (var 1) : PTm 2)
          with [hMK, .eqRefl _] using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector]
      have hcr : Δ ⊢[PRAAx]
          rationalScale (Mi * Ki) (natCode (frobMatchCount Mi p' mi bi b'i))
            (rationalProjector (Mi * Ki)) ≐
          rationalScale L' (natCode (frobFactorMatch F p' k x')) (rationalProjector L') := by
        unfold frobFactorMatch
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (rationalProjector (var 0)) : PTm 2)
          with [hMK, .eqRefl _] using [subst_rationalScale, subst_natCode, subst_rationalProjector]
      exact hc.eqSymm.eqTrans (h0.eqTrans hcr)
    have hL1 : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L') (multiFrobPairingProd F L' p' (succ k) x') ≐
        rationalProduct (cyclicTensor L') L'
          (rationalProduct (cyclicTensor L') L' (rationalProjector L') (multiFrobPairingProd F L' p' k x'))
          (frobFactorEmbedding F p' k x') := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor L') L' (rationalProjector L') (multiFrobPairingProd F L' p' (succ k) x') ≐
          rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (rationalProduct (cyclicTensor L') L' (multiFrobPairingProd F L' p' k x')
              (frobFactorEmbedding F p' k x')) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', .eqRefl _, multiFrobPairingProd_succ F L' p' k x']
          using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (cyclic_product_assoc L' _ _ _).eqSymm
    have hL2 : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L'
          (rationalProduct (cyclicTensor L') L' (rationalProjector L') (multiFrobPairingProd F L' p' k x'))
          (frobFactorEmbedding F p' k x') ≐
        rationalScale L' (natCode (multiFrobMatchProd F p' k x'))
          (rationalProduct (cyclicTensor L') L' (rationalProjector L') (frobFactorEmbedding F p' k x')) := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor L') L'
            (rationalProduct (cyclicTensor L') L' (rationalProjector L') (multiFrobPairingProd F L' p' k x'))
            (frobFactorEmbedding F p' k x') ≐
          rationalProduct (cyclicTensor L') L'
            (rationalScale L' (natCode (multiFrobMatchProd F p' k x')) (rationalProjector L'))
            (frobFactorEmbedding F p' k x') := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', hih', .eqRefl _] using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (cyclic_product_scale_left L' _ _ _)
    have hL3 : Δ ⊢[PRAAx]
        rationalScale L' (natCode (multiFrobMatchProd F p' k x'))
          (rationalProduct (cyclicTensor L') L' (rationalProjector L') (frobFactorEmbedding F p' k x')) ≐
        rationalScale L' (natCode (multiFrobMatchProd F p' k x' * frobFactorMatch F p' k x'))
          (rationalProjector L') := by
      have hc : Δ ⊢[PRAAx]
          rationalScale L' (natCode (multiFrobMatchProd F p' k x'))
            (rationalProduct (cyclicTensor L') L' (rationalProjector L') (frobFactorEmbedding F p' k x')) ≐
          rationalScale L' (natCode (multiFrobMatchProd F p' k x'))
            (rationalScale L' (natCode (frobFactorMatch F p' k x')) (rationalProjector L')) := by
        ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', .eqRefl _, hstep_fac] using [subst_rationalScale]
      exact hc.eqTrans (rationalScale_mul_scale L' _ _ _)
    have hps : Δ ⊢[PRAAx]
        multiFrobMatchProd F p' (succ k) x' ≐
        multiFrobMatchProd F p' k x' * frobFactorMatch F p' k x' :=
      (prod_succ' (frobFactorMatchBody F) k _).eqTrans
        (congrMul (.eqRefl _) (frobFactorMatchBody_at F p' k x'))
    have hR : Δ ⊢[PRAAx]
        rationalScale L' (natCode (multiFrobMatchProd F p' k x' * frobFactorMatch F p' k x'))
          (rationalProjector L') ≐
        rationalScale L' (natCode (multiFrobMatchProd F p' (succ k) x')) (rationalProjector L') := by
      ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
        with [.eqRefl L', hps.eqSymm, .eqRefl _] using [subst_rationalScale, subst_natCode]
    exact hL1.eqTrans (hL2.eqTrans (hL3.eqTrans hR))

/-- Exact projection of a multi-factor embedded Frobenius pairing product modulo `E_L`. -/
theorem multiFrobPairingProd_mul_projector (F : PTm 2) (L p s x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hval : Γ ⊢[PRAAx] frobFactorTupleValid F L p s x) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L
        (rationalProjector L) (multiFrobPairingProd F L p s x) ≐
      rationalScale L (natCode (multiFrobMatchProd F p s x)) (rationalProjector L) :=
  (multiFrobPairingProd_mul_projector_prefix F L p s s x hL hval).impE (le_refl s)

/-- All-matched specialization: when every factor matches with count `1`, the projected
multi-factor product equals `E_L`. -/
theorem multiFrobPairingProd_mul_projector_all_match (F : PTm 2) (L p s x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hval : Γ ⊢[PRAAx] frobFactorTupleValid F L p s x)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      frobFactorMatch F (Syn.shift p) (var 0) (Syn.shift x) ≐ one)) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L
        (rationalProjector L) (multiFrobPairingProd F L p s x) ≐
      rationalProjector L := by
  have hp1 : Γ ⊢[PRAAx] multiFrobMatchProd F p s x ≐ one := by
    unfold multiFrobMatchProd
    refine (prod_congr_bounded (frobFactorMatchBody F) (one : PTm 2) (pairT p x) zero s ?_).eqTrans
      (prod_one s zero)
    ipra_enter [hi] using [subst_inst2, subst_pairT, subst_frobFactorMatch]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let i : PTm (n + 1) := var 0
    have hmatch_i := hall.allOpen.wk.impE hi
    have hres := (frobFactorMatchBody_at F (S p) i (S x)).eqTrans hmatch_i
    simpa only [inst2, one, PTm.subst_succ, PTm.subst_zero] using hres
  have h1 := multiFrobPairingProd_mul_projector F L p s x hL hval
  have h2 : Γ ⊢[PRAAx]
      rationalScale L (natCode (multiFrobMatchProd F p s x)) (rationalProjector L) ≐
      rationalScale L (natCode one) (rationalProjector L) := by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl L, hp1, .eqRefl _] using [subst_rationalScale, subst_natCode]
  exact h1.eqTrans (h2.eqTrans (rationalScale_one_projector L hL))

/-- Mismatch specialization: if any single factor `i₀ < s` has match count `0`, the projected
multi-factor product vanishes modulo `E_L`. -/
theorem multiFrobPairingProd_mul_projector_mismatch (F : PTm 2) (L p s i₀ x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hval : Γ ⊢[PRAAx] frobFactorTupleValid F L p s x)
    (hi₀ : Γ ⊢[PRAAx] lt i₀ s) (hzero : Γ ⊢[PRAAx] frobFactorMatch F p i₀ x ≐ zero) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L
        (rationalProjector L) (multiFrobPairingProd F L p s x) ≐
      rationalZero L := by
  have hp0 : Γ ⊢[PRAAx] multiFrobMatchProd F p s x ≐ zero := by
    unfold multiFrobMatchProd
    exact prod_zero_of (frobFactorMatchBody F) hi₀
      ((frobFactorMatchBody_at F p i₀ x).eqTrans hzero)
  have h1 := multiFrobPairingProd_mul_projector F L p s x hL hval
  have h2 : Γ ⊢[PRAAx]
      rationalScale L (natCode (multiFrobMatchProd F p s x)) (rationalProjector L) ≐
      rationalScale L (natCode zero) (rationalProjector L) := by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl L, hp0, .eqRefl _] using [subst_rationalScale, subst_natCode]
  exact h1.eqTrans (h2.eqTrans (rationalScale_zero_vec L _))

private def weightedMultiFrobMatchBody (W F : PTm 2) : PTm 2 :=
  let r := var 1
  let p := fstT (fstT r)
  let s := sndT (fstT r)
  let x := sndT r
  inst2 W (var 0) x * multiFrobMatchProd F p s (pairT (var 0) x)

private theorem weightedMultiFrobMatchBody_at (W F : PTm 2) (p s t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedMultiFrobMatchBody W F) t (pairT (pairT p s) x) ≐
      inst2 W t x * multiFrobMatchProd F p s (pairT t x) := by
  refine (by ipra_eval [weightedMultiFrobMatchBody, subst_inst2, subst_multiFrobMatchProd, subst_pairT] :
    Γ ⊢[PRAAx] inst2 (weightedMultiFrobMatchBody W F) t (pairT (pairT p s) x) ≐
      Syn.subst ![t, sndT (pairT (pairT p s) x)] W * multiFrobMatchProd F p s (pairT t x)).eqTrans ?_
  have hsnd : Syn.subst ![t, sndT (pairT (pairT p s) x)] W =
      inst2 W t (sndT (pairT (pairT p s) x)) := rfl
  rw [hsnd]
  exact congrMul (congrInst2 W (.eqRefl t) (snd_pair _ _)) (.eqRefl _)

/-- Weighted sum of scalar multi-factor match products. -/
def weightedMultiFrobMatchSum (W F : PTm 2) (p s T x : PTm n) : PTm n :=
  ap2 (sumF (weightedMultiFrobMatchBody W F)) T (pairT (pairT p s) x)

ipra_subst weightedMultiFrobMatchSum [subst_sumF_app, subst_pairT]

private def weightedMultiFrobSumBase : PTm 1 := rationalZero (fstT (var 0))

private def weightedMultiFrobSumStep (W F : PTm 2) : PTm 3 :=
  let L := fstT (var 2)
  let p := fstT (sndT (var 2))
  let s := fstT (sndT (sndT (var 2)))
  let x := sndT (sndT (sndT (var 2)))
  rationalAdd L (var 1)
    (rationalScale L (natCode (inst2 W (var 0) x))
      (multiFrobPairingProd F L p s (pairT (var 0) x)))

/-- Weighted sum of multi-factor embedded Frobenius pairing products at period `L`. -/
def weightedMultiFrobPairingSum (W F : PTm 2) (L p s T x : PTm n) : PTm n :=
  ap2 (rec2 weightedMultiFrobSumBase (weightedMultiFrobSumStep W F)) T (pairT L (pairT p (pairT s x)))

ipra_subst weightedMultiFrobPairingSum [subst_ap2, subst_pairT]

private theorem weightedMultiFrobPairingSum_zero (W F : PTm 2) (L p s x : PTm n) :
    Γ ⊢[PRAAx] weightedMultiFrobPairingSum W F L p s zero x ≐ rationalZero L := by
  unfold weightedMultiFrobPairingSum
  refine (rec2_zero weightedMultiFrobSumBase (weightedMultiFrobSumStep W F)
    (pairT L (pairT p (pairT s x)))).eqTrans ?_
  ipra_eval [weightedMultiFrobSumBase, subst_rationalZero]

private theorem weightedMultiFrobPairingSum_succ (W F : PTm 2) (L p s k x : PTm n) :
    Γ ⊢[PRAAx] weightedMultiFrobPairingSum W F L p s (succ k) x ≐
      rationalAdd L (weightedMultiFrobPairingSum W F L p s k x)
        (rationalScale L (natCode (inst2 W k x))
          (multiFrobPairingProd F L p s (pairT k x))) := by
  unfold weightedMultiFrobPairingSum
  refine (rec2_succ weightedMultiFrobSumBase (weightedMultiFrobSumStep W F) k
    (pairT L (pairT p (pairT s x)))).eqTrans ?_
  simp only [weightedMultiFrobSumStep, subst_rationalAdd, subst_rationalScale,
    subst_natCode, subst_inst2, subst_multiFrobPairingProd, subst_pairT,
    subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  let pl := pairT L (pairT p (pairT s x))
  have hL : Γ ⊢[PRAAx] fstT pl ≐ L := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (sndT pl) ≐ p := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT pl)) ≐ s :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hx : Γ ⊢[PRAAx] sndT (sndT (sndT pl)) ≐ x :=
    (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  ipra_congr (rationalAdd (var 0) (var 1)
    (rationalScale (var 0) (natCode (inst2 W (var 2) (var 5)))
      (multiFrobPairingProd F (var 0) (var 3) (var 4) (pairT (var 2) (var 5)))) : PTm 6)
    with [hL, .eqRefl _, .eqRefl k, hp, hs, hx]
    using [subst_rationalAdd, subst_rationalScale, subst_natCode, subst_inst2,
      subst_multiFrobPairingProd, subst_pairT]

private def valAllFm (F : PTm 2) (L p s T x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶
    frobFactorTupleValid F (Syn.shift L) (Syn.shift p) (Syn.shift s)
      (pairT (var 0) (Syn.shift x)))

private theorem subst_valAllFm {k r : ℕ} (σ : Fin k → PTm r)
    (F : PTm 2) (L p s T x : PTm k) :
    (valAllFm F L p s T x).subst σ =
      valAllFm F (Syn.subst σ L) (Syn.subst σ p) (Syn.subst σ s)
        (Syn.subst σ T) (Syn.subst σ x) := by
  simp only [valAllFm, Fm.subst_all, Fm.subst_imp, subst_lt,
    subst_frobFactorTupleValid, subst_pairT, Syn.subst_var,
    Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem valAllFm_at {F : PTm 2} {L p s T k x : PTm n}
    (h : Γ ⊢[PRAAx] valAllFm F L p s T x) (hlt : Γ ⊢[PRAAx] lt k T) :
    Γ ⊢[PRAAx] frobFactorTupleValid F L p s (pairT k x) := by
  unfold valAllFm at h
  have h1 := h.allE k
  have h2 : Γ ⊢[PRAAx] lt k T ⟶ frobFactorTupleValid F L p s (pairT k x) := by
    simpa only [Fm.subst_imp, subst_lt, subst_frobFactorTupleValid, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h1
  exact h2.impE hlt

/-- Exact projection of any prefix `k ≤ T` of a weighted sum of multi-factor embedded Frobenius
pairing products modulo `E_L`. Keeping `hval` in `Γ` makes the induction formula quantifier-free. -/
private theorem weightedMultiFrobPairingSum_mul_projector_prefix (W F : PTm 2) (L p s T k x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (hval : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      frobFactorTupleValid F (Syn.shift L) (Syn.shift p) (Syn.shift s)
        (pairT (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le k T ⟶
      rationalProduct (cyclicTensor L) L
        (rationalProjector L) (weightedMultiFrobPairingSum W F L p s k x) ≐
      rationalScale L (natCode (weightedMultiFrobMatchSum W F p s k x)) (rationalProjector L) := by
  have hval0 : Γ ⊢[PRAAx] valAllFm F L p s T x := hval
  ipra_induct k using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_rationalProduct,
    subst_cyclicTensor, subst_rationalProjector, subst_weightedMultiFrobPairingSum,
    subst_rationalScale, subst_natCode, subst_weightedMultiFrobMatchSum,
    Syn.subst_shift, Syn.shift_subst]
  · refine .impI ?_
    let Δ0 := le zero T :: Γ
    have h1 : Δ0 ⊢[PRAAx]
        rationalProduct (cyclicTensor L) L (rationalProjector L)
          (weightedMultiFrobPairingSum W F L p s zero x) ≐
        rationalZero L := by
      have hc : Δ0 ⊢[PRAAx]
          rationalProduct (cyclicTensor L) L (rationalProjector L)
            (weightedMultiFrobPairingSum W F L p s zero x) ≐
          rationalProduct (cyclicTensor L) L (rationalProjector L) (rationalZero L) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L, .eqRefl _, weightedMultiFrobPairingSum_zero W F L p s x]
          using [subst_rationalProduct, subst_cyclicTensor]
      exact hc.eqTrans (rational_product_zero_right _ _ _)
    have h0 : Δ0 ⊢[PRAAx] weightedMultiFrobMatchSum W F p s zero x ≐ zero := sum_zero _ _
    have hR : Δ0 ⊢[PRAAx]
        rationalScale L (natCode (weightedMultiFrobMatchSum W F p s zero x)) (rationalProjector L) ≐
        rationalZero L := by
      have hc : Δ0 ⊢[PRAAx]
          rationalScale L (natCode (weightedMultiFrobMatchSum W F p s zero x)) (rationalProjector L) ≐
          rationalScale L (natCode zero) (rationalProjector L) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl L, h0, .eqRefl _] using [subst_rationalScale, subst_natCode]
      exact hc.eqTrans (rationalScale_zero_vec L _)
    exact h1.eqTrans hR.eqSymm
  · ipra_step [ih] with [hL, hval0]
      using [Fm.subst_imp, subst_le, subst_rationalProduct,
        subst_cyclicTensor, subst_rationalProjector, subst_weightedMultiFrobPairingSum,
        subst_rationalScale, subst_natCode, subst_weightedMultiFrobMatchSum, subst_valAllFm]
    ipra_scope k sh Δ0 shifting [L]
    refine .impI ?_
    let p' := sh p; let s' := sh s; let T' := sh T; let x' := sh x
    let Δ := le (succ k) T' :: Δ0
    have hlt_k : Δ ⊢[PRAAx] lt k T' := Prf.hyp0
    have hle_k : Δ ⊢[PRAAx] le k T' := le_trans (le_succ_local k) hlt_k
    have hL' : Δ ⊢[PRAAx] le one L' := Prf.wk (ψ := le (succ k) T') hL
    have hval' : Δ ⊢[PRAAx] valAllFm F L' p' s' T' x' := Prf.wk (ψ := le (succ k) T') hval0
    have hval_k : Δ ⊢[PRAAx] frobFactorTupleValid F L' p' s' (pairT k x') :=
      valAllFm_at hval' hlt_k
    have hih' : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L')
          (weightedMultiFrobPairingSum W F L' p' s' k x') ≐
        rationalScale L' (natCode (weightedMultiFrobMatchSum W F p' s' k x')) (rationalProjector L') :=
      (Prf.wk (ψ := le (succ k) T') ih).impE hle_k
    have hterm : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L')
          (rationalScale L' (natCode (inst2 W k x')) (multiFrobPairingProd F L' p' s' (pairT k x'))) ≐
        rationalScale L' (natCode (inst2 W k x' * multiFrobMatchProd F p' s' (pairT k x')))
          (rationalProjector L') := by
      refine (cyclic_product_scale_right L' (natCode (inst2 W k x')) _ _).eqTrans ?_
      have hsub : Δ ⊢[PRAAx]
          rationalScale L' (natCode (inst2 W k x'))
            (rationalProduct (cyclicTensor L') L' (rationalProjector L')
              (multiFrobPairingProd F L' p' s' (pairT k x'))) ≐
          rationalScale L' (natCode (inst2 W k x'))
            (rationalScale L' (natCode (multiFrobMatchProd F p' s' (pairT k x')))
              (rationalProjector L')) := by
        ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', .eqRefl _, multiFrobPairingProd_mul_projector F L' p' s' (pairT k x') hL' hval_k]
          using [subst_rationalScale]
      exact hsub.eqTrans (rationalScale_mul_scale L' _ _ _)
    have hL1 : Δ ⊢[PRAAx]
        rationalProduct (cyclicTensor L') L' (rationalProjector L')
          (weightedMultiFrobPairingSum W F L' p' s' (succ k) x') ≐
        rationalAdd L'
          (rationalScale L' (natCode (weightedMultiFrobMatchSum W F p' s' k x')) (rationalProjector L'))
          (rationalScale L' (natCode (inst2 W k x' * multiFrobMatchProd F p' s' (pairT k x')))
            (rationalProjector L')) := by
      have hc : Δ ⊢[PRAAx]
          rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (weightedMultiFrobPairingSum W F L' p' s' (succ k) x') ≐
          rationalProduct (cyclicTensor L') L' (rationalProjector L')
            (rationalAdd L' (weightedMultiFrobPairingSum W F L' p' s' k x')
              (rationalScale L' (natCode (inst2 W k x'))
                (multiFrobPairingProd F L' p' s' (pairT k x')))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl L', .eqRefl _, weightedMultiFrobPairingSum_succ W F L' p' s' k x']
          using [subst_rationalProduct, subst_cyclicTensor]
      refine hc.eqTrans ((rational_product_add_right _ _ _ _ _).eqTrans ?_)
      ipra_congr (rationalAdd (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L', hih', hterm] using [subst_rationalAdd]
    have hstep : Δ ⊢[PRAAx]
        weightedMultiFrobMatchSum W F p' s' (succ k) x' ≐
        weightedMultiFrobMatchSum W F p' s' k x' +
          inst2 W k x' * multiFrobMatchProd F p' s' (pairT k x') :=
      (sum_succ' (weightedMultiFrobMatchBody W F) k _).eqTrans
        (congrAdd (.eqRefl _) (weightedMultiFrobMatchBody_at W F p' s' k x'))
    have hsc : Δ ⊢[PRAAx]
        rationalScale L' (natCode (weightedMultiFrobMatchSum W F p' s' k x' +
          inst2 W k x' * multiFrobMatchProd F p' s' (pairT k x'))) (rationalProjector L') ≐
        rationalScale L' (natCode (weightedMultiFrobMatchSum W F p' s' (succ k) x'))
          (rationalProjector L') := by
      ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
        with [.eqRefl L', hstep.eqSymm, .eqRefl _] using [subst_rationalScale, subst_natCode]
    exact hL1.eqTrans ((rationalAdd_scale_mul L' _ _ _).eqTrans hsc)

/-- Exact projection of a weighted sum of multi-factor embedded Frobenius pairing products
modulo `E_L`. -/
theorem weightedMultiFrobPairingSum_mul_projector (W F : PTm 2) (L p s T x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (hval : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      frobFactorTupleValid F (Syn.shift L) (Syn.shift p) (Syn.shift s)
        (pairT (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L
        (rationalProjector L) (weightedMultiFrobPairingSum W F L p s T x) ≐
      rationalScale L (natCode (weightedMultiFrobMatchSum W F p s T x)) (rationalProjector L) :=
  (weightedMultiFrobPairingSum_mul_projector_prefix W F L p s T T x hL hval).impE (le_refl T)

private def otherZero (F : PTm 2) (p s T t₀ x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶
    neg (var 0 ≐ Syn.shift t₀) ⟶
    multiFrobMatchProd F (Syn.shift p) (Syn.shift s) (pairT (var 0) (Syn.shift x)) ≐ zero)

private theorem subst_otherZero {k r : ℕ} (σ : Fin k → PTm r)
    (F : PTm 2) (p s T t₀ x : PTm k) :
    (otherZero F p s T t₀ x).subst σ =
      otherZero F (Syn.subst σ p) (Syn.subst σ s) (Syn.subst σ T)
        (Syn.subst σ t₀) (Syn.subst σ x) := by
  simp only [otherZero, neg, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot,
    subst_lt, subst_multiFrobMatchProd, subst_pairT, PTm.subst_zero,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

private theorem otherZero_at {F : PTm 2} {p s T t₀ t x : PTm n}
    (h : Γ ⊢[PRAAx] otherZero F p s T t₀ x)
    (hlt : Γ ⊢[PRAAx] lt t T) (hne : Γ ⊢[PRAAx] neg (t ≐ t₀)) :
    Γ ⊢[PRAAx] multiFrobMatchProd F p s (pairT t x) ≐ zero := by
  unfold otherZero at h
  have h1 := h.allE t
  have h2 : Γ ⊢[PRAAx] lt t T ⟶ neg (t ≐ t₀) ⟶ multiFrobMatchProd F p s (pairT t x) ≐ zero := by
    simpa only [neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, subst_lt,
      subst_multiFrobMatchProd, subst_pairT, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h1
  exact (h2.impE hlt).impE hne

/-- Unique-match specialization: when a unique index `t₀ < T` matches with product `1` and all
other indices `t < T` yield `0`, the projected weighted sum equals `W(t₀, x) · E_L`. -/
theorem weightedMultiFrobPairingSum_mul_projector_unique_match (W F : PTm 2)
    (L p s T t₀ x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (hval : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      frobFactorTupleValid F (Syn.shift L) (Syn.shift p) (Syn.shift s)
        (pairT (var 0) (Syn.shift x))))
    (ht₀ : Γ ⊢[PRAAx] lt t₀ T)
    (hmatch : Γ ⊢[PRAAx] multiFrobMatchProd F p s (pairT t₀ x) ≐ one)
    (hother : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶
      neg (var 0 ≐ Syn.shift t₀) ⟶
      multiFrobMatchProd F (Syn.shift p) (Syn.shift s) (pairT (var 0) (Syn.shift x)) ≐ zero)) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor L) L
        (rationalProjector L) (weightedMultiFrobPairingSum W F L p s T x) ≐
      rationalScale L (natCode (inst2 W t₀ x)) (rationalProjector L) := by
  let body := weightedMultiFrobMatchBody W F
  let pl := pairT (pairT p s) x
  have hother' : Γ ⊢[PRAAx] otherZero F p s T t₀ x := hother
  have hsp3 := (congrAp2 (sumF body) (split_at_lt ht₀) (.eqRefl pl)).eqTrans
    (sum_split₃ body t₀ one (monus T (succ t₀)) pl)
  have hseg1 : Γ ⊢[PRAAx] ap2 (sumF body) t₀ pl ≐ zero := by
    refine sum_zero_of_bounded body pl t₀ ?_
    ipra_enter [ht] with [ht₀, hother'] using [subst_inst2, subst_pairT, subst_otherZero]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let t : PTm (n + 1) := var 0
    let Δt := lt t (S t₀) :: List.map Fm.shift Γ
    have hlt_T : Δt ⊢[PRAAx] lt t (S T) := le_trans ht (le_of_lt ht₀)
    have hne : Δt ⊢[PRAAx] neg (t ≐ S t₀) :=
      .impI (lt_irrefl (S t₀) .bot (le_congr (congrSucc Prf.hyp0) (.eqRefl _) ht.wk))
    have hzero_t : Δt ⊢[PRAAx] multiFrobMatchProd F (S p) (S s) (pairT t (S x)) ≐ zero :=
      otherZero_at hother' hlt_T hne
    have hpl : Δt ⊢[PRAAx] S pl ≐ pairT (pairT (S p) (S s)) (S x) := by
      simp only [S, pl, subst_pairT]; exact .eqRefl _
    exact (congrInst2 body (.eqRefl t) hpl).eqTrans
      ((weightedMultiFrobMatchBody_at W F (S p) (S s) t (S x)).eqTrans
        ((congrMul (.eqRefl _) hzero_t).eqTrans (mul_zero _)))
  have hseg2 : Γ ⊢[PRAAx] ap2 (sumF (offB body)) one (pairT t₀ pl) ≐ inst2 W t₀ x := by
    have h1 := sum_singleton (Γ := Γ) (offB body) (pairT t₀ pl)
    have hoff : Γ ⊢[PRAAx] inst2 (offB body) zero (pairT t₀ pl) ≐
        inst2 W (t₀ + zero) x * multiFrobMatchProd F p s (pairT (t₀ + zero) x) := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (congrInst2 body (congrAdd (fst_pair _ _) (.eqRefl zero)) (snd_pair _ _)).eqTrans
        (weightedMultiFrobMatchBody_at W F p s (t₀ + zero) x)
    have h0 : Γ ⊢[PRAAx] t₀ + zero ≐ t₀ := add_zero t₀
    have hc : Γ ⊢[PRAAx]
        inst2 W (t₀ + zero) x * multiFrobMatchProd F p s (pairT (t₀ + zero) x) ≐
        inst2 W t₀ x * multiFrobMatchProd F p s (pairT t₀ x) := by
      ipra_congr (inst2 W (var 0) (var 1) * multiFrobMatchProd F (var 2) (var 3) (pairT (var 0) (var 1)) : PTm 4)
        with [h0, .eqRefl x, .eqRefl p, .eqRefl s]
        using [subst_inst2, subst_multiFrobMatchProd, subst_pairT]
    exact h1.eqTrans (hoff.eqTrans (hc.eqTrans ((congrMul (.eqRefl _) hmatch).eqTrans (Common.mul_one_right _))))
  have hseg3 : Γ ⊢[PRAAx] ap2 (sumF (offB body)) (monus T (succ t₀)) (pairT (t₀ + one) pl) ≐ zero := by
    refine sum_zero_of_bounded (offB body) (pairT (t₀ + one) pl) (monus T (succ t₀)) ?_
    ipra_enter [hj] with [ht₀, hother'] using [subst_inst2, subst_pairT, subst_otherZero]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let j : PTm (n + 1) := var 0
    let Δj := lt j (monus (S T) (succ (S t₀))) :: List.map Fm.shift Γ
    have hl : Δj ⊢[PRAAx] succ (S t₀ + one + j) ≐ succ (S t₀) + succ j := by ipra_ring
    have hlt_T : Δj ⊢[PRAAx] lt (S t₀ + one + j) (S T) :=
      le_congr hl.eqSymm (eq_add_of_le ht₀).eqSymm (add_le_add_left (succ (S t₀)) hj)
    have hgt : Δj ⊢[PRAAx] lt (S t₀) (S t₀ + one + j) := le_of_eq_add (d := j) (by ipra_ring)
    have hne : Δj ⊢[PRAAx] neg (S t₀ + one + j ≐ S t₀) :=
      .impI (lt_irrefl (S t₀) .bot (le_congr (.eqRefl _) Prf.hyp0 hgt.wk))
    have hpl : Δj ⊢[PRAAx] S pl ≐ pairT (pairT (S p) (S s)) (S x) := by
      simp only [S, pl, subst_pairT]; exact .eqRefl _
    have hoff : Δj ⊢[PRAAx] inst2 (offB body) j (pairT (S t₀ + one) (S pl)) ≐
        inst2 W (S t₀ + one + j) (S x) *
          multiFrobMatchProd F (S p) (S s) (pairT (S t₀ + one + j) (S x)) := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hfst : Δj ⊢[PRAAx] fstT (pairT (S t₀ + one) (S pl)) + j ≐ S t₀ + one + j :=
        congrAdd (fst_pair (S t₀ + one) (S pl)) (.eqRefl j)
      have hsnd : Δj ⊢[PRAAx] sndT (pairT (S t₀ + one) (S pl)) ≐ pairT (pairT (S p) (S s)) (S x) :=
        (snd_pair (S t₀ + one) (S pl)).eqTrans hpl
      exact (congrInst2 body hfst hsnd).eqTrans
        (weightedMultiFrobMatchBody_at (Γ := Δj) W F (S p) (S s) (S t₀ + one + j) (S x))
    have hzero_j : Δj ⊢[PRAAx] multiFrobMatchProd F (S p) (S s) (pairT (S t₀ + one + j) (S x)) ≐ zero :=
      otherZero_at hother' hlt_T hne
    exact hoff.eqTrans ((congrMul (.eqRefl _) hzero_j).eqTrans (mul_zero _))
  have hsum_eq : Γ ⊢[PRAAx] weightedMultiFrobMatchSum W F p s T x ≐ inst2 W t₀ x :=
    hsp3.eqTrans ((congrAdd (congrAdd hseg1 hseg2) hseg3).eqTrans
      ((congrAdd (zero_add _) (.eqRefl zero)).eqTrans (add_zero _)))
  refine (weightedMultiFrobPairingSum_mul_projector W F L p s T x hL hval).eqTrans ?_
  ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
    with [.eqRefl L, hsum_eq, .eqRefl _] using [subst_rationalScale, subst_natCode]

#print axioms sameFrobOrbit_refl
#print axioms sameFrobOrbit_symm
#print axioms sameFrobOrbit_trans
#print axioms sameFrobOrbit_unit_mul
#print axioms sameFrobOrbit_of_unit_mul
#print axioms frobMatchCount_unit_mul
#print axioms unit_preserves_div_zero
#print axioms unit_preserves_coprime
#print axioms unitOrbitVec_at
#print axioms unit_frobPacketHit_eq_mul_unitOrbitHit
#print axioms unit_frobPacketVec_eq_scale_unitOrbitVec
#print axioms unitOrbitVec_unitInvariant
#print axioms unitOrbitVec_mul_projector
#print axioms unit_frobPacketVec_mul_projector
#print axioms multiFrobPairingProd_zero
#print axioms multiFrobPairingProd_succ
#print axioms multiFrobPairingProd_mul_projector
#print axioms multiFrobPairingProd_mul_projector_all_match
#print axioms multiFrobPairingProd_mul_projector_mismatch
#print axioms weightedMultiFrobPairingSum_mul_projector
#print axioms weightedMultiFrobPairingSum_mul_projector_unique_match

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
