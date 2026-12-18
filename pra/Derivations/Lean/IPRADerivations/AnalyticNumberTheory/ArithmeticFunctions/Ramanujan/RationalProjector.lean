import IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicProjector
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # The normalized rational cyclic Ramanujan projector and unit-invariant packet readout

Lifts the signed cyclic Ramanujan projector of `Ramanujan/CyclicProjector.lean`
to canonical packed rational vectors of width `P` in the cyclic group algebra
`rationalProduct (cyclicTensor P) P` (`single_place_packets.md`, §"Rational
arithmetic for the packets"):

- `rationalProjector P` (`E_P = (1 / P) ∑_{a < P} C_P(a) [a]`):
  - `rationalProjector_zero`: `(E_P)_0 = φ(P) / P` (`nonzero` for `P ≥ 1`),
  - `rationalProjector_period_one`: `E_1 = [0]` (`rationalBasis P zero`),
  - `rationalProjector_conjugate`: `cyclicConjugate P E_P ≐ E_P`,
  - `rationalProjector_unit_at`: `(E_P)_{(u c) mod P} ≐ (E_P)_c` for `gcd(P, u) = 1`,
  - `rationalProjector_idempotent`: `E_P * E_P ≐ E_P` (exact unscaled idempotence),
- `subgroupAverage P d F` (`H_d = (1 / d) ∑_{j < d} [j F]` for `P = d F`):
  - `rationalProjector_annihilate_subgroup_left` / `_right`: `H_d * E_P ≐ 0` and
    `E_P * H_d ≐ 0` (`rationalZero P`) for `d ≥ 2`,
- Unit-invariant rational vector readout (`rationalUnitInvariant P Y`):
  - `projectorReadout P Y = (Y * E_P)_0 / (E_P)_0`,
  - `coordinateMobiusReadout_eq_projectorReadout`:
    `∑_{a < P} Y_a · μ(P / gcd(P, a)) / φ(P / gcd(P, a)) ≐ projectorReadout P Y`,
  - `divisorMobiusReadout_eq_projectorReadout`:
    `∑_{g ∣ P} Y_{g mod P} · μ(P / g) ≐ projectorReadout P Y`,
  - `projector_unit_invariant_readout` / `_left`:
    `Y * E_P ≐ E_P * Y ≐ rationalScale P (projectorReadout P Y) E_P`,
  - `projector_unit_invariant_conjugate`: `cyclicConjugate P (E_P * Y) ≐ E_P * Y`,
  - `projector_scaled_product`, `projector_unit_invariant_product`, and
    `projectorReadout_of_scale` for Gram pairings on the `E_P`-projected line. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors (modSub subst_modSub modSub_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (phi_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply recode subst_recode recode_guard recode_value
  represents subst_represents multiply_guard)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative positive_product)
open RationalArgmin (rationalEq subst_rationalEq denominator_positive)
open RationalDivision (divide subst_divide divide_congr reciprocal multiply_divide_cancel
  divide_multiply_right multiply_reciprocal_right multiply_one_right rationalEq_of_eq)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value
  integerCode subst_integerCode)
open RationalNormalForm (wellFormed normalize_well_formed normalize_fixed_point)
open RationalPrimeValuation (nonzero value_of_representation)
open RationalRepresentations (represents_self represents_multiply)
open RationalSignedInteger (represents_one)
open RationalSignedCommonDenominator (sum_normalize)
open RationalFiniteSum (sum subst_sum)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private scaleBody from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalVectorScaling

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem subst_phi {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (phi a) = phi (Syn.subst σ a) := by
  simp [phi, subst_ap2]

private theorem subst_sg_local {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (sg a) = sg (Syn.subst σ a) := by
  simp [sg]

private theorem subst_mobiusZ {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    (mobiusZ a).subst σ = mobiusZ (Syn.subst σ a) := by
  simp [mobiusZ, ZT.subst, muP, muN, Mobius.sq, Mobius.om, rem, subst_ap2, subst_eqb,
    PTm.subst_mul, two, one, PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-! ## Helper lemmas on `phi`, `nonzero`, and `divide` -/

private theorem phi_one_le {M : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le one (phi M) :=
  Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hM))

private theorem nonzero_of_represents_nat {b K P : PTm n}
    (hK : Γ ⊢[PRAAx] le one K) (hP : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] represents b (ZT.ofNat K) P) :
    Γ ⊢[PRAAx] nonzero b :=
  (value_of_representation two b P (ZT.ofNat K) prime_two
    (le_congr (.eqRefl one) (zabs_ofNat K).eqSymm hK) hP hb).andE₁

private theorem divide_eq_normalize_of_natDen {a b D K P : PTm n} {u : ZT n}
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K) (hP : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] represents a u D)
    (hb : Γ ⊢[PRAAx] represents b (ZT.ofNat K) P) :
    Γ ⊢[PRAAx] divide a b ≐ normalize (u * ZT.ofNat P) (D * K) := by
  let q := normalize (u * ZT.ofNat P) (D * K)
  have hDK : Γ ⊢[PRAAx] le one (D * K) := positive_product hD hK
  have hb_nz : Γ ⊢[PRAAx] nonzero b := nonzero_of_represents_nat hK hP hb
  have hqb : Γ ⊢[PRAAx] multiply q b ≐ recode a :=
    wellFormed_eq_of_represents (positive_product hDK hP) (denominator_positive a)
      (multiply_guard q b) (recode_guard a)
      (represents_multiply q b _ _ _ _ (normalize_preserves_value _ _ hDK) hb)
      (recode_value a) (by
        apply ZT.derive
        have e := ZT.toZ_eq ha
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e ⊢
        linear_combination 𝔞 K * 𝔞 P * e)
  have hdb : Γ ⊢[PRAAx] multiply (divide a b) b ≐ multiply q b :=
    (multiply_divide_cancel a b hb_nz).eqTrans hqb.eqSymm
  have lhs_cancel : Γ ⊢[PRAAx] multiply (multiply (divide a b) b) (reciprocal b) ≐ divide a b :=
    (multiply_associative (divide a b) b (reciprocal b)).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_reciprocal_right b hb_nz)).eqTrans
        ((multiply_one_right (divide a b)).eqTrans
          (normalize_fixed_point (divide a b) (multiply_guard a (reciprocal b)))))
  have rhs_cancel : Γ ⊢[PRAAx] multiply (multiply q b) (reciprocal b) ≐ q :=
    (multiply_associative q b (reciprocal b)).eqTrans
      ((multiply_congr (.eqRefl _) (multiply_reciprocal_right b hb_nz)).eqTrans
        ((multiply_one_right q).eqTrans
          (normalize_fixed_point q (normalize_well_formed _ _ hDK))))
  exact lhs_cancel.eqSymm.eqTrans ((multiply_congr hdb (.eqRefl _)).eqTrans rhs_cancel)

/-! ## The normalized rational cyclic Ramanujan projector `E_P` -/

private def rationalProjectorBody : PTm 2 :=
  normalize (signed (var 1) (var 0)) (var 1)

/-- The normalized rational cyclic Ramanujan projector
`E_P = (1 / P) ∑_{c < P} C_P(c) [c]` as a packed rational vector of length `P`. -/
def rationalProjector (P : PTm n) : PTm n :=
  sequence rationalProjectorBody P P

ipra_subst rationalProjector [subst_sequence]

theorem rationalProjector_at (P c : PTm n) (hc : Γ ⊢[PRAAx] lt c P) :
    Γ ⊢[PRAAx] entry (rationalProjector P) c ≐ normalize (signed P c) P := by
  refine (sequence_decode rationalProjectorBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, P] (normalize (signed (var 1) (var 0)) (var 1)) ≐ _
  simp only [subst_normalize, subst_signed, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem rationalProjector_represents (P c : PTm n) (hc : Γ ⊢[PRAAx] lt c P) :
    Γ ⊢[PRAAx] represents (entry (rationalProjector P) c) (samples.val c P) P := by
  have hp : Γ ⊢[PRAAx] le one P := le_trans (Common.one_le_succ c) hc
  have he := rationalProjector_at P c hc
  rw [samples_at]
  ipra_rw [he] using [subst_represents, subst_signed]
  exact normalize_preserves_value (signed P c) P hp

private theorem rationalProjector_represents_all (P : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      represents (entry (Syn.shift (rationalProjector P)) (var 0))
        (samples.val (var 0) (Syn.shift P)) (Syn.shift P)) := by
  ipra_enter [hc] using [subst_represents, subst_rationalProjector, ZB.subst_val]
  exact rationalProjector_represents (Syn.shift P) (var 0) hc

/-- The zero coordinate of `E_P` is `φ(P) / P`. -/
theorem rationalProjector_zero {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] entry (rationalProjector P) zero ≐ normalize (ZT.ofNat (phi P)) P :=
  (rationalProjector_at P zero hp).eqTrans
    (normalize_congr_cross hp hp (by
      apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (signed_zero hp)]))

theorem rationalProjector_zero_represents {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] represents (entry (rationalProjector P) zero) (ZT.ofNat (phi P)) P := by
  have he := rationalProjector_zero hp
  ipra_rw [he] using [subst_represents]
  exact normalize_preserves_value (ZT.ofNat (phi P)) P hp

/-- For `P ≥ 1`, `(E_P)_0 = φ(P) / P` is nonzero. -/
theorem rationalProjector_zero_nonzero {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] nonzero (entry (rationalProjector P) zero) :=
  nonzero_of_represents_nat (phi_one_le hp) hp (rationalProjector_zero_represents hp)

/-- At period `P ≐ 1`, `E_1` is literally the unit basis vector `[0]`. -/
theorem rationalProjector_period_one {P : PTm n} (h1 : Γ ⊢[PRAAx] P ≐ one) :
    Γ ⊢[PRAAx] rationalProjector P ≐ rationalBasis P zero := by
  refine packed_vectors_eq_of_entries P _ _ ⟨rationalProjectorBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [h1] using [subst_rationalProjector, subst_rationalBasis]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: Γ.map Fm.shift
  have hle0 : Δ ⊢[PRAAx] le c zero := by ipra_le sl hc with natEq h1
  have hc0 : Δ ⊢[PRAAx] c ≐ zero := le_antisymm hle0 (zero_le c)
  have hp : Δ ⊢[PRAAx] le one (S P) := le_congr (.eqRefl one) h1.eqSymm (le_refl one)
  have hphi0 : Δ ⊢[PRAAx] phi (S P) ≐ phi one := by
    ipra_congr (phi (var 0) : PTm 1) with [h1] using [subst_phi]
  have hphi1 : Δ ⊢[PRAAx] phi (S P) ≐ one := hphi0.eqTrans phi_one
  have lhs_rep : Δ ⊢[PRAAx] represents (entry (rationalProjector (S P)) c) (ZT.ofNat one) one := by
    have r0 := rationalProjector_zero_represents (Γ := Δ) hp
    have ec : Δ ⊢[PRAAx] entry (rationalProjector (S P)) c ≐ entry (rationalProjector (S P)) zero :=
      entry_congr (.eqRefl _) hc0
    ipra_rw [ec] using [subst_represents]
    apply ZT.derive
    have e := ZT.toZ_eq r0
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at e ⊢
    rw [natEq hphi1, natEq h1] at e
    simpa only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, sub_zero, one] using e
  have rhs_eq : Δ ⊢[PRAAx] entry (rationalBasis (S P) zero) c ≐ natCode one :=
    (rational_basis_at (S P) zero c hc).eqTrans
      (GaussianRationalSyntheticBounds.natCode_congr (eqb_of_eq hc0))
  have wfl : Δ ⊢[PRAAx] wellFormed (entry (rationalProjector (S P)) c) := by
    have he := rationalProjector_at (S P) c hc
    ipra_rw [he] using [RationalNormalForm.subst_wellFormed]
    exact normalize_well_formed _ _ hp
  have wfr : Δ ⊢[PRAAx] wellFormed (entry (rationalBasis (S P) zero) c) := by
    ipra_rw [rhs_eq] using [RationalNormalForm.subst_wellFormed]
    exact normalize_well_formed _ _ (le_refl one)
  have rhs_rep : Δ ⊢[PRAAx] represents (entry (rationalBasis (S P) zero) c) (ZT.ofNat one) one := by
    ipra_rw [rhs_eq] using [subst_represents]
    exact natCode_represents one
  exact wellFormed_eq_of_represents (le_refl one) (le_refl one) wfl wfr lhs_rep rhs_rep
    (ZT.derive rfl)

/-- Cyclic conjugation fixes `E_P`: `cyclicConjugate P (rationalProjector P) ≐ rationalProjector P`. -/
theorem rationalProjector_conjugate (P : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate P (rationalProjector P) ≐ rationalProjector P := by
  refine packed_vectors_eq_of_entries P _ _ ⟨_, _, rfl⟩ ⟨rationalProjectorBody, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_cyclicConjugate, subst_rationalProjector]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: Γ.map Fm.shift
  have hp : Δ ⊢[PRAAx] le one (S P) := le_trans (Common.one_le_succ c) hc
  have hp_pos := Common.pos_of_one_le hp
  have hsub_lt := modSub_lt hp_pos zero c
  have h1 := cyclic_conjugate_at (S P) (rationalProjector (S P)) c hc
  have h2 := rationalProjector_at (S P) (modSub (S P) zero c) hsub_lt
  have h3 := rationalProjector_at (S P) c hc
  have hnorm : Δ ⊢[PRAAx] normalize (signed (S P) (modSub (S P) zero c)) (S P) ≐
      normalize (signed (S P) c) (S P) :=
    normalize_congr_cross hp hp (by
      apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (signed_modSub_zero hp c)])
  have hrec : Δ ⊢[PRAAx] recode (entry (rationalProjector (S P)) (modSub (S P) zero c)) ≐
      normalize (signed (S P) c) (S P) :=
    (RationalDivision.recode_eq_of_rationalEq (rationalEq_of_eq (h2.eqTrans hnorm))).eqTrans
      (normalize_fixed_point _ (normalize_well_formed _ _ hp))
  exact h1.eqTrans (hrec.eqTrans h3.eqSymm)

/-- Unit invariance of `E_P` on live coordinates: `(E_P)_{(u c) mod P} ≐ (E_P)_c` for `gcd(P, u) = 1`. -/
theorem rationalProjector_unit_at {P u c : PTm n}
    (hc : Γ ⊢[PRAAx] lt c P) (hu : Γ ⊢[PRAAx] gcd P u ≐ one) :
    Γ ⊢[PRAAx] entry (rationalProjector P) (rem (u * c) P) ≐ entry (rationalProjector P) c := by
  have hp : Γ ⊢[PRAAx] le one P := le_trans (Common.one_le_succ c) hc
  have hp_pos := Common.pos_of_one_le hp
  have hrem_lt : Γ ⊢[PRAAx] lt (rem (u * c) P) P := (dm hp_pos (u * c)).andE₂
  exact (rationalProjector_at P (rem (u * c) P) hrem_lt).eqTrans
    ((normalize_congr_cross hp hp (by
      apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (signed_unit c hp hu)])).eqTrans
      (rationalProjector_at P c hc).eqSymm)

/-! ## True unscaled idempotence `E_P * E_P ≐ E_P` -/

/-- Exact unscaled idempotence of the rational cyclic Ramanujan projector in `cyclicTensor P`:
`rationalProduct (cyclicTensor P) P (rationalProjector P) (rationalProjector P) ≐ rationalProjector P`. -/
theorem rationalProjector_idempotent (P : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (rationalProjector P) (rationalProjector P) ≐
      rationalProjector P := by
  refine packed_vectors_eq_of_entries P _ _ ⟨vectorBody, _, rfl⟩ ⟨rationalProjectorBody, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: Γ.map Fm.shift
  have hp : Δ ⊢[PRAAx] le one (S P) := le_trans (Common.one_le_succ c) hc
  have hC : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (S P)) ⟶
      ZT.eq ((signedDot samples (shiftRevZB samples)).val (var 0)
          (Syn.shift (pairT (S P) (pairT (pairT (S P) c) (S P)))))
        (samples.val (var 0) (Syn.shift (S P)) *
          samples.val (modSub (Syn.shift (S P)) (Syn.shift c) (var 0)) (Syn.shift (S P)))) := by
    ipra_enter [_hu] using [ZB.subst_val, subst_pairT, ZT.subst_eq, ZT.subst_mul, subst_modSub]
    exact cyclicConv_term samples samples (Syn.shift (S P)) (Syn.shift c)
      (Syn.shift (S P)) (Syn.shift (S P)) (var 0)
  have hrep := cyclic_product_represented samples samples (signedDot samples (shiftRevZB samples))
    hp hp hc (rationalProjector_represents_all (S P)) (rationalProjector_represents_all (S P)) hC
  have hidem := projector_idempotent hp c
  have hnorm : Δ ⊢[PRAAx] normalize (cyclicConv samples samples (S P) c (S P) (S P)) (S P * S P) ≐
      normalize (signed (S P) c) (S P) :=
    (normalize_congr_cross (positive_product hp hp) (positive_product hp hp) (by
      apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hidem])).eqTrans
      (normalize_cancel_left hp hp)
  exact hrep.eqTrans (hnorm.eqTrans (rationalProjector_at (S P) c hc).eqSymm)

/-! ## Subgroup average vectors `H_d` and subgroup annihilation `H_d * E_P ≐ 0` -/

private def subgroupAverageBody : PTm 2 :=
  normalize (ZT.ofNat (eqb (rem (var 0) (sndT (var 1))) zero)) (fstT (var 1))

/-- Subgroup average vector `H_d = (1 / d) ∑_{j < d} [j F]` for `P = d · F`. -/
def subgroupAverage (P d F : PTm n) : PTm n :=
  sequence subgroupAverageBody P (pairT d F)

ipra_subst subgroupAverage [subst_sequence, subst_pairT]

theorem subgroupAverage_at (P d F c : PTm n) (hc : Γ ⊢[PRAAx] lt c P) :
    Γ ⊢[PRAAx] entry (subgroupAverage P d F) c ≐
      normalize (ZT.ofNat (eqb (rem c F) zero)) d := by
  refine (sequence_decode subgroupAverageBody hc).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![c, pairT d F] subgroupAverageBody ≐ _
  simp only [subgroupAverageBody, subst_normalize, ZT.subst_ofNat, subst_eqb, rem, subst_ap2,
    subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (normalize (ZT.ofNat (eqb (ap2 remF (var 0) (var 1)) zero)) (var 2) : PTm 3)
    with [.eqRefl c, snd_pair d F, fst_pair d F]
    using [subst_normalize, ZT.subst_ofNat, subst_eqb, subst_ap2, PTm.subst_zero]

theorem subgroupAverage_represents {P d F c : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] lt c P) :
    Γ ⊢[PRAAx] represents (entry (subgroupAverage P d F) c)
      ((ZB.ofNat mulMask).val c F) d := by
  have he := subgroupAverage_at P d F c hc
  have hm : (ZB.ofNat mulMask).val c F = ZT.ofNat (eqb (rem c F) zero) := by
    simp [ZB.val, ZB.ofNat, mulMask, inst2, ZT.ofNat]
  rw [hm]
  ipra_rw [he] using [subst_represents]
  exact normalize_preserves_value _ d hd

private theorem subgroupAverage_represents_all (P : PTm n) {d F : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      represents (entry (Syn.shift (subgroupAverage P d F)) (var 0))
        ((ZB.ofNat mulMask).val (var 0) (Syn.shift F)) (Syn.shift d)) := by
  ipra_enter [hu] with [hd] using [subst_represents, subst_subgroupAverage, ZB.subst_val]
  exact subgroupAverage_represents hd hu

/-- Left subgroup annihilation: for `P ≐ d * F` with `P ≥ 1` and `d ≥ 2`,
`rationalProduct (cyclicTensor P) P (subgroupAverage P d F) (rationalProjector P) ≐ rationalZero P`. -/
theorem rationalProjector_annihilate_subgroup_left {P d F : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (eF : Γ ⊢[PRAAx] P ≐ d * F) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (subgroupAverage P d F) (rationalProjector P) ≐
      rationalZero P := by
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd
  refine packed_vectors_eq_of_entries P _ _ ⟨vectorBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hp, eF, hd, hd1]
    using [subst_rationalProduct, subst_cyclicTensor, subst_subgroupAverage,
      subst_rationalProjector, subst_rationalZero]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: Γ.map Fm.shift
  have hp_pos := Common.pos_of_one_le hp
  have hC : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (S P)) ⟶
      ZT.eq ((signedDot (ZB.ofNat mulMask) (shiftRevZB samples)).val (var 0)
          (Syn.shift (pairT (S F) (pairT (pairT (S P) c) (S P)))))
        ((ZB.ofNat mulMask).val (var 0) (Syn.shift (S F)) *
          samples.val (modSub (Syn.shift (S P)) (Syn.shift c) (var 0)) (Syn.shift (S P)))) := by
    ipra_enter [_hu] using [ZB.subst_val, subst_pairT, ZT.subst_eq, ZT.subst_mul, subst_modSub]
    exact cyclicConv_term (ZB.ofNat mulMask) samples (Syn.shift (S P)) (Syn.shift c)
      (Syn.shift (S F)) (Syn.shift (S P)) (var 0)
  have hrep := cyclic_product_represented (ZB.ofNat mulMask) samples
    (signedDot (ZB.ofNat mulMask) (shiftRevZB samples))
    hd1 hp hc (subgroupAverage_represents_all (S P) (F := S F) hd1)
    (rationalProjector_represents_all (S P)) hC
  have hann := subgroup_annihilate hp_pos eF hd c
  let convZ := cyclicConv (ZB.ofNat mulMask) samples (S P) c (S F) (S P)
  have hzero_norm : Δ ⊢[PRAAx] normalize convZ (S d * S P) ≐ natCode zero :=
    wellFormed_eq_of_represents (positive_product hd1 hp) (le_refl one)
      (normalize_well_formed convZ (S d * S P) (positive_product hd1 hp))
      (normalize_well_formed (ZT.ofNat zero) one (le_refl one))
      (normalize_preserves_value convZ (S d * S P) (positive_product hd1 hp))
      (natCode_represents zero)
      (by
        apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hann, ZT.toZ_ofNat]
        simp only [Q.mk_zero, map_zero]; ring)
  exact hrep.eqTrans (hzero_norm.eqTrans (rational_zero_at (S P) c hc).eqSymm)

/-- Right subgroup annihilation: `E_P * H_d ≐ 0` for `P ≐ d * F`, `P ≥ 1`, `d ≥ 2`. -/
theorem rationalProjector_annihilate_subgroup_right {P d F : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (eF : Γ ⊢[PRAAx] P ≐ d * F) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (rationalProjector P) (subgroupAverage P d F) ≐
      rationalZero P :=
  (cyclic_product_comm P (rationalProjector P) (subgroupAverage P d F)).eqTrans
    (rationalProjector_annihilate_subgroup_left hp eF hd)

/-! ## Rational unit-invariant vectors and scalar readouts -/

/-- Object-language unit invariance of a packed rational vector `Y` of length `P`:
`∀ a < P, ∀ w < P, gcd(w, P) = 1 → rationalEq (entry Y ((w · a) mod P)) (entry Y a)`. -/
def rationalUnitInvariant (P Y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift P) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift P)) ⟶
      gcd (var 0) (Syn.shift (Syn.shift P)) ≐ one ⟶
      rationalEq
        (entry (Syn.shift (Syn.shift Y)) (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift P))))
        (entry (Syn.shift (Syn.shift Y)) (Syn.shift (var 0)))))

private theorem subst_rationalUnitInvariant {m : ℕ} (σ : Fin n → PTm m) (P Y : PTm n) :
    (rationalUnitInvariant P Y).subst σ =
      rationalUnitInvariant (Syn.subst σ P) (Syn.subst σ Y) := by
  simp only [rationalUnitInvariant, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
    subst_rationalEq, subst_entry, rem, subst_ap2, PTm.subst_mul, subst_gcd,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst,
    one, PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- Clearing a `rationalUnitInvariant` vector `Y` via `scaledNumeratorZB` produces a
`CyclicProjector.unitInvariant` signed integer body. -/
theorem scaledNumerator_unitInvariant {P Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant P Y) :
    Γ ⊢[PRAAx] unitInvariant scaledNumeratorZB P (pairT P Y) := by
  have hp_pos := Common.pos_of_one_le hp
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let S1 (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let w : PTm (n + 2) := var 0
  let a : PTm (n + 2) := Syn.shift (var 0)
  let P2 : PTm (n + 2) := Syn.shift (Syn.shift P)
  let Y2 : PTm (n + 2) := Syn.shift (Syn.shift Y)
  let Δ₂ : List (Fm PTm (n + 2)) :=
    (gcd w P2 ≐ one) ::
      lt w P2 ::
        (lt (var 0) (Syn.shift P)).shift ::
          ((Γ.map Fm.shift).map Fm.shift)
  have hcop : Δ₂ ⊢[PRAAx] gcd w P2 ≐ one := Prf.hyp0
  have hw : Δ₂ ⊢[PRAAx] lt w P2 := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
  have ha : Δ₂ ⊢[PRAAx] lt a P2 := by
    simpa only [Δ₂, a, P2, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) :
        Δ₂ ⊢[PRAAx] (lt (var 0) (Syn.shift P)).shift)
  have hp2 : Δ₂ ⊢[PRAAx] P2 ≐ succ (pred P2) := by
    simpa only [Δ₂, P2, S2, S1, Fm.shift, Syn.shift, Fm.subst_eq, PTm.subst_pred,
      ConciseIPRA.PTm.subst_succ] using hp_pos.shift.shift.wk.wk.wk
  have hrem_lt : Δ₂ ⊢[PRAAx] lt (rem (w * a) P2) P2 := (dm hp2 (w * a)).andE₂
  have hinv_a : ((lt (var 0) (Syn.shift P)) :: Γ.map Fm.shift) ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift (Syn.shift P)) ⟶
        gcd (var 0) (Syn.shift (Syn.shift P)) ≐ one ⟶
        rationalEq
          (entry (Syn.shift (Syn.shift Y)) (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift P))))
          (entry (Syn.shift (Syn.shift Y)) (Syn.shift (var 0)))) :=
    hinv.allOpen.wk.impE Prf.hyp0
  have hreq : Δ₂ ⊢[PRAAx] rationalEq (entry Y2 (rem (w * a) P2)) (entry Y2 a) :=
    (hinv_a.allOpen.wk.wk.impE hw).impE hcop
  have hpair : Syn.shift (Syn.shift (pairT P Y)) = pairT P2 Y2 := by
    simp [P2, Y2, Syn.shift, subst_pairT]
  rw [hpair]
  exact scaledNumerator_eq_of_rationalEq hrem_lt ha hreq

/-- Möbius-free computational scalar readout `(Y * E_P)_0 / (E_P)_0`
(`single_place_packets.md` line 215). -/
def projectorReadout (P Y : PTm n) : PTm n :=
  divide (entry (rationalProduct (cyclicTensor P) P Y (rationalProjector P)) zero)
    (entry (rationalProjector P) zero)

ipra_subst projectorReadout [subst_divide, subst_entry, subst_rationalProduct,
  subst_cyclicTensor, subst_rationalProjector]

private theorem scaledNumerator_represents_all (P Y : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      represents (entry (Syn.shift Y) (var 0))
        (scaledNumeratorZB.val (var 0) (Syn.shift (pairT P Y)))
        (Syn.shift (vectorDenominator P Y))) := by
  ipra_enter [hi] using [subst_represents, ZB.subst_val, subst_pairT, subst_vectorDenominator]
  exact vector_entry_represents (Syn.shift P) (Syn.shift Y) (var 0) hi

private theorem conv_with_projector_at {P Y c : PTm n} (hc : Γ ⊢[PRAAx] lt c P) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor P) P Y (rationalProjector P)) c ≐
      normalize (cyclicConv scaledNumeratorZB samples P c (pairT P Y) P)
        (vectorDenominator P Y * P) := by
  have hp : Γ ⊢[PRAAx] le one P := le_trans (Common.one_le_succ c) hc
  have hD : Γ ⊢[PRAAx] le one (vectorDenominator P Y) := vectorDenominator_pos P Y
  have hC : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      ZT.eq ((signedDot scaledNumeratorZB (shiftRevZB samples)).val (var 0)
          (Syn.shift (pairT (pairT P Y) (pairT (pairT P c) P))))
        (scaledNumeratorZB.val (var 0) (Syn.shift (pairT P Y)) *
          samples.val (modSub (Syn.shift P) (Syn.shift c) (var 0)) (Syn.shift P))) := by
    ipra_enter [_hu] using [ZB.subst_val, subst_pairT, ZT.subst_eq, ZT.subst_mul, subst_modSub]
    exact cyclicConv_term scaledNumeratorZB samples (Syn.shift P) (Syn.shift c)
      (pairT (Syn.shift P) (Syn.shift Y)) (Syn.shift P) (var 0)
  exact cyclic_product_represented scaledNumeratorZB samples
    (signedDot scaledNumeratorZB (shiftRevZB samples))
    hD hp hc (scaledNumerator_represents_all P Y) (rationalProjector_represents_all P) hC

/-- Closed-form normalized fraction for `projectorReadout P Y` over `vectorDenominator P Y * phi P`
(valid for every rational vector `Y` and `P ≥ 1`). -/
theorem projectorReadout_eq_normalize {P Y : PTm n} (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] projectorReadout P Y ≐
      normalize (cyclicConv scaledNumeratorZB samples P zero (pairT P Y) P)
        (vectorDenominator P Y * phi P) := by
  let D := vectorDenominator P Y
  let num0 := cyclicConv scaledNumeratorZB samples P zero (pairT P Y) P
  have hD : Γ ⊢[PRAAx] le one D := vectorDenominator_pos P Y
  have hDP : Γ ⊢[PRAAx] le one (D * P) := positive_product hD hp
  have hphi : Γ ⊢[PRAAx] le one (phi P) := phi_one_le hp
  have hnum_eq := conv_with_projector_at (Y := Y) hp
  have ha : Γ ⊢[PRAAx] represents
      (entry (rationalProduct (cyclicTensor P) P Y (rationalProjector P)) zero)
      num0 (D * P) := by
    ipra_rw [hnum_eq] using [subst_represents]
    exact normalize_preserves_value num0 (D * P) hDP
  have hb := rationalProjector_zero_represents hp
  have hdiv := divide_eq_normalize_of_natDen hDP hphi hp ha hb
  refine hdiv.eqTrans ?_
  refine normalize_congr_cross (positive_product hDP hphi) (positive_product hD hphi) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  ring

/-! ## Coordinatewise and divisor Möbius readout formulas -/

private def coordinateMobiusBody : PTm 2 :=
  let P := fstT (var 1)
  let Y := sndT (var 1)
  let q := quo P (gcd P (var 0))
  multiply (entry Y (var 0)) (normalize (mobiusZ q) (phi q))

/-- Coordinatewise Möbius readout `∑_{a < P} Y_a · μ(P / gcd(P, a)) / φ(P / gcd(P, a))`
(`single_place_packets.md` eq. 211). -/
def coordinateMobiusReadout (P Y : PTm n) : PTm n :=
  sum coordinateMobiusBody P (pairT P Y)

ipra_subst coordinateMobiusReadout [subst_sum, subst_pairT]

/-- For every packed rational vector `Y` and `P ≥ 1`, the coordinatewise Möbius sum of
`single_place_packets.md` eq. 211 equals the zero-coordinate ratio `projectorReadout P Y`. -/
theorem coordinateMobiusReadout_eq_projectorReadout {P Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] coordinateMobiusReadout P Y ≐ projectorReadout P Y := by
  let D := vectorDenominator P Y
  have hD : Γ ⊢[PRAAx] le one D := vectorDenominator_pos P Y
  have hphi : Γ ⊢[PRAAx] le one (phi P) := phi_one_le hp
  have hp_pos := Common.pos_of_one_le hp
  refine Prf.eqTrans ?_ (projectorReadout_eq_normalize (Y := Y) hp).eqSymm
  unfold coordinateMobiusReadout cyclicConv
  refine sum_normalize coordinateMobiusBody (signedDot scaledNumeratorZB (shiftRevZB samples))
    P (pairT P Y) (pairT (pairT P Y) (pairT (pairT P zero) P)) (D * phi P)
    (positive_product hD hphi) ?_
  ipra_enter [ha] with [hp, hp_pos, hphi]
    using [subst_represents, subst_pairT, ZB.subst_val, PTm.subst_mul, subst_vectorDenominator,
      subst_phi]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let a : PTm (n + 1) := var 0
  let Δ := lt a (S P) :: Γ.map Fm.shift
  let g := gcd (S P) a
  let q₀ := quo (S P) g
  have hg_pos : Δ ⊢[PRAAx] g ≐ succ (pred g) :=
    gcd_pos (B := a) hp_pos
  have eg : Δ ⊢[PRAAx] S P ≐ g * q₀ :=
    eq_of_dvd' hg_pos (gcd_dvd_at hg_pos).andE₁
  have hq_pos : Δ ⊢[PRAAx] q₀ ≐ succ (pred q₀) :=
    pos_of_eq_mul hp_pos eg
  have hq1 : Δ ⊢[PRAAx] le one q₀ := Common.one_le_of_pos hq_pos
  have hphi_q : Δ ⊢[PRAAx] le one (phi q₀) := phi_one_le hq1
  have hholder := holder_formula hp a
  have hrefl := signed_modSub_zero hp a
  have hs1 := signed_one hq1
  have hnorm_eq : Δ ⊢[PRAAx] normalize (mobiusZ q₀) (phi q₀) ≐
      normalize (signed (S P) (modSub (S P) zero a)) (phi (S P)) :=
    normalize_congr_cross hphi_q hphi (by
      apply ZT.derive
      have eh := ZT.toZ_eq hholder
      have er := ZT.toZ_eq hrefl
      have em := ZT.toZ_eq hs1
      dsimp only [q₀, g] at eh em ⊢
      rw [ZT.toZ_mul, ZT.toZ_mul, er]
      rw [ZT.toZ_mul, ZT.toZ_mul, em] at eh
      simp only [ZT.toZ_ofNat] at eh ⊢
      linear_combination -eh)
  have hbody_eq : Δ ⊢[PRAAx] inst2 coordinateMobiusBody a (pairT (S P) (S Y)) ≐
      multiply (entry (S Y) a) (normalize (mobiusZ q₀) (phi q₀)) := by
    let P_p := fstT (pairT (S P) (S Y))
    let Y_p := sndT (pairT (S P) (S Y))
    have eP_p : Δ ⊢[PRAAx] P_p ≐ S P := fst_pair (S P) (S Y)
    have eY_p : Δ ⊢[PRAAx] Y_p ≐ S Y := snd_pair (S P) (S Y)
    have eg_p : Δ ⊢[PRAAx] gcd P_p a ≐ g :=
      DiophantineNumberTheory.QuarticStep.congrGcd eP_p (.eqRefl a)
    have eq_p : Δ ⊢[PRAAx] quo P_p (gcd P_p a) ≐ q₀ :=
      congrAp2 quoF eP_p eg_p
    have hsub : inst2 coordinateMobiusBody a (pairT (S P) (S Y)) =
        multiply (entry Y_p a) (normalize (mobiusZ (quo P_p (gcd P_p a))) (phi (quo P_p (gcd P_p a)))) := by
      change Syn.subst ![a, pairT (S P) (S Y)] coordinateMobiusBody = _
      simp only [coordinateMobiusBody, subst_multiply, subst_entry, subst_normalize,
        subst_mobiusZ, phi, quo, subst_ap2,
        subst_gcd, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [hsub]
    have en : Δ ⊢[PRAAx]
        normalize (mobiusZ (quo P_p (gcd P_p a))) (phi (quo P_p (gcd P_p a))) ≐
          normalize (mobiusZ q₀) (phi q₀) := by
      ipra_congr (normalize (mobiusZ (var 0)) (phi (var 0)) : PTm 1) with [eq_p]
        using [subst_normalize, subst_mobiusZ, subst_phi]
    exact multiply_congr (entry_congr eY_p (.eqRefl a)) en
  have rY := vector_entry_represents (Γ := Δ) (S P) (S Y) a ha
  have rPhi : Δ ⊢[PRAAx] represents (normalize (mobiusZ q₀) (phi q₀))
      (samples.val (modSub (S P) zero a) (S P)) (phi (S P)) := by
    rw [samples_at]
    ipra_rw [hnorm_eq] using [subst_represents, subst_signed]
    exact normalize_preserves_value _ _ hphi
  have rMul := represents_multiply (entry (S Y) a) (normalize (mobiusZ q₀) (phi q₀)) _ _ _ _ rY rPhi
  have eTerm := cyclicConv_term (Γ := Δ) scaledNumeratorZB samples (S P) zero
    (pairT (S P) (S Y)) (S P) a
  have rBody : Δ ⊢[PRAAx] represents (inst2 coordinateMobiusBody a (pairT (S P) (S Y)))
      (scaledNumeratorZB.val a (pairT (S P) (S Y)) *
        samples.val (modSub (S P) zero a) (S P))
      (vectorDenominator (S P) (S Y) * phi (S P)) := by
    ipra_rw [hbody_eq] using [subst_represents, ZB.subst_val]
    exact rMul
  apply ZT.derive
  have e1 := ZT.toZ_eq rBody
  have e2 := ZT.toZ_eq eTerm
  simp only [D, subst_vectorDenominator, ZT.toZ_mul] at e1 e2 ⊢
  rw [e2]
  exact e1

private def divisorMobiusBody : PTm 2 :=
  let P := fstT (var 1)
  let Y := sndT (var 1)
  multiply (natCode (sg (var 0) * eqb (rem P (var 0)) zero))
    (multiply (entry Y (rem (var 0) P)) (integerCode (signed (quo P (var 0)) one)))

/-- Divisor-grouped Möbius readout `∑_{g ≤ P, g ≥ 1, g ∣ P} Y_{g mod P} · μ(P / g)`. -/
def divisorMobiusReadout (P Y : PTm n) : PTm n :=
  sum divisorMobiusBody (succ P) (pairT P Y)

ipra_subst divisorMobiusReadout [subst_sum, subst_pairT]

/-- For a `rationalUnitInvariant` vector `Y` and `P ≥ 1`, `divisorMobiusReadout P Y`
equals `projectorReadout P Y` (and hence also `coordinateMobiusReadout P Y`). -/
theorem divisorMobiusReadout_eq_projectorReadout {P Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant P Y) :
    Γ ⊢[PRAAx] divisorMobiusReadout P Y ≐ projectorReadout P Y := by
  let D := vectorDenominator P Y
  have hD : Γ ⊢[PRAAx] le one D := vectorDenominator_pos P Y
  have hphi : Γ ⊢[PRAAx] le one (phi P) := phi_one_le hp
  have hp_pos := Common.pos_of_one_le hp
  have hinvZ := scaledNumerator_unitInvariant hp hinv
  have hmob0 := unit_invariant_mobius_readout scaledNumeratorZB hp hinvZ zero
  have hs0 := signed_zero hp
  have hread_norm : Γ ⊢[PRAAx] projectorReadout P Y ≐
      normalize (divisorReadout scaledNumeratorZB P (pairT P Y)) D := by
    refine (projectorReadout_eq_normalize hp).eqTrans ?_
    refine (normalize_congr_cross (positive_product hD hphi) (positive_product hphi hD) ?_).eqTrans
      (normalize_cancel_left hphi hD)
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hmob0, ZT.toZ_mul, ZT.toZ_eq hs0]
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring
  refine Prf.eqTrans ?_ hread_norm.eqSymm
  unfold divisorMobiusReadout divisorReadout
  refine sum_normalize divisorMobiusBody (divisorReadoutBody scaledNumeratorZB) (succ P)
    (pairT P Y) (pairT P (pairT P Y)) D hD ?_
  ipra_enter [_hg] with [hp, hp_pos]
    using [subst_represents, subst_pairT, ZB.subst_val, subst_vectorDenominator]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let g : PTm (n + 1) := var 0
  let Δ := lt g (S P).succ :: Γ.map Fm.shift
  have hrem_lt : Δ ⊢[PRAAx] lt (rem g (S P)) (S P) := (dm hp_pos g).andE₂
  have hbody_eq : Δ ⊢[PRAAx] inst2 divisorMobiusBody g (pairT (S P) (S Y)) ≐
      multiply (natCode (sg g * eqb (rem (S P) g) zero))
        (multiply (entry (S Y) (rem g (S P))) (integerCode (signed (quo (S P) g) one))) := by
    let P_p := fstT (pairT (S P) (S Y))
    let Y_p := sndT (pairT (S P) (S Y))
    have eP_p : Δ ⊢[PRAAx] P_p ≐ S P := fst_pair (S P) (S Y)
    have eY_p : Δ ⊢[PRAAx] Y_p ≐ S Y := snd_pair (S P) (S Y)
    have hsub : inst2 divisorMobiusBody g (pairT (S P) (S Y)) =
        multiply (natCode (sg g * eqb (rem P_p g) zero))
          (multiply (entry Y_p (rem g P_p)) (integerCode (signed (quo P_p g) one))) := by
      change Syn.subst ![g, pairT (S P) (S Y)] divisorMobiusBody = _
      simp only [divisorMobiusBody, subst_multiply, subst_natCode, PTm.subst_mul,
        subst_sg_local, one, ConciseIPRA.PTm.subst_succ, PTm.subst_zero,
        subst_eqb, rem, quo, subst_ap2, subst_entry, subst_integerCode, subst_signed,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [hsub]
    have eMask : Δ ⊢[PRAAx] natCode (sg g * eqb (rem P_p g) zero) ≐
        natCode (sg g * eqb (rem (S P) g) zero) :=
      GaussianRationalSyntheticBounds.natCode_congr
        (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF eP_p (.eqRefl g)) (.eqRefl zero)))
    have eEntry : Δ ⊢[PRAAx] entry Y_p (rem g P_p) ≐ entry (S Y) (rem g (S P)) :=
      entry_congr eY_p (congrAp2 remF (.eqRefl g) eP_p)
    have eInt : Δ ⊢[PRAAx] integerCode (signed (quo P_p g) one) ≐
        integerCode (signed (quo (S P) g) one) := by
      have eq_q : Δ ⊢[PRAAx] quo P_p g ≐ quo (S P) g := congrAp2 quoF eP_p (.eqRefl g)
      ipra_congr (integerCode (signed (var 0) one) : PTm 1) with [eq_q]
        using [subst_integerCode, subst_signed, one, ConciseIPRA.PTm.subst_succ, PTm.subst_zero]
    exact multiply_congr eMask (multiply_congr eEntry eInt)
  have rMask := natCode_represents (Γ := Δ) (sg g * eqb (rem (S P) g) zero)
  have rEntry := vector_entry_represents (Γ := Δ) (S P) (S Y) (rem g (S P)) hrem_lt
  have rInt := represents_one (Γ := Δ) (signed (quo (S P) g) one)
  have rMul := represents_multiply
    (natCode (sg g * eqb (rem (S P) g) zero))
    (multiply (entry (S Y) (rem g (S P))) (integerCode (signed (quo (S P) g) one)))
    _ _ _ _ rMask
    (represents_multiply
      (entry (S Y) (rem g (S P)))
      (integerCode (signed (quo (S P) g) one))
      _ _ _ _ rEntry rInt)
  have rBody : Δ ⊢[PRAAx] represents (inst2 divisorMobiusBody g (pairT (S P) (S Y)))
      (ZT.ofNat (sg g * eqb (rem (S P) g) zero) *
        (scaledNumeratorZB.val (rem g (S P)) (pairT (S P) (S Y)) *
          signed (quo (S P) g) one))
      (one * (vectorDenominator (S P) (S Y) * one)) := by
    ipra_rw [hbody_eq] using [subst_represents, ZB.subst_val]
    exact rMul
  have hval_eq : ZT.toZ Δ ((divisorReadoutBody scaledNumeratorZB).val g
      (pairT (S P) (pairT (S P) (S Y)))) =
      ZT.toZ Δ (ZT.ofNat (sg g * eqb (rem (S P) g) zero) *
        (scaledNumeratorZB.val (rem g (S P)) (pairT (S P) (S Y)) *
          signed (quo (S P) g) one)) := by
    let z := pairT (S P) (pairT (S P) (S Y))
    have hP_z : Δ ⊢[PRAAx] fstT z ≐ S P := fst_pair _ _
    have hy_z : Δ ⊢[PRAAx] sndT z ≐ pairT (S P) (S Y) := snd_pair _ _
    have hdef : (divisorReadoutBody scaledNumeratorZB).val g z =
        ZT.ofNat (sg g * eqb (rem (fstT z) g) zero) *
          scaledNumeratorZB.val (rem g (fstT z)) (sndT z) *
          signed (quo (fstT z) g) one := by
      change (ZT.ofNat (sg (var 0) * eqb (rem (fstT (var 1)) (var 0)) zero) *
          scaledNumeratorZB.val (rem (var 0) (fstT (var 1))) (sndT (var 1)) *
          signed (quo (fstT (var 1)) (var 0)) one).subst ![g, z] = _
      simp only [ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_signed,
        PTm.subst_mul, subst_sg_local, one, ConciseIPRA.PTm.subst_succ, PTm.subst_zero,
        subst_eqb, rem, quo, subst_ap2, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm : Δ ⊢[PRAAx] sg g * eqb (rem (fstT z) g) zero ≐ sg g * eqb (rem (S P) g) zero :=
      congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF hP_z (.eqRefl g)) (.eqRefl zero))
    have hy_eq : Δ ⊢[PRAAx] ZT.eq (scaledNumeratorZB.val (rem g (fstT z)) (sndT z))
        (scaledNumeratorZB.val (rem g (S P)) (pairT (S P) (S Y))) :=
      ZT.eq_of_parts
        (congrInst2 scaledNumeratorZB.pos (congrAp2 remF (.eqRefl g) hP_z) hy_z)
        (congrInst2 scaledNumeratorZB.neg (congrAp2 remF (.eqRefl g) hP_z) hy_z)
    have hs_eq : Δ ⊢[PRAAx] ZT.eq (signed (quo (fstT z) g) one) (signed (quo (S P) g) one) :=
      ZT.eq_of_parts
        (congrAp2 _ (congrSucc (congrAp2 quoF hP_z (.eqRefl g)))
          (congrPairT (congrAp2 quoF hP_z (.eqRefl g)) (.eqRefl one)))
        (congrAp2 _ (congrSucc (congrAp2 quoF hP_z (.eqRefl g)))
          (congrPairT (congrAp2 quoF hP_z (.eqRefl g)) (.eqRefl one)))
    rw [hdef]
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    rw [natEq hm, ZT.toZ_eq hy_eq, ZT.toZ_eq hs_eq]
    ring
  apply ZT.derive
  have e1 := ZT.toZ_eq rBody
  rw [ZT.toZ_mul, hval_eq]
  simp only [D, subst_vectorDenominator, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul,
    Q.mk_one, map_one] at e1 ⊢
  linear_combination e1

/-! ## Vector readout equation `Y * E_P ≐ E_P * Y ≐ (projectorReadout P Y) · E_P` -/

/-- Main rational vector readout identity (`single_place_packets.md` eq. 211–215):
for any `rationalUnitInvariant` vector `Y` and `P ≥ 1`,
`rationalProduct (cyclicTensor P) P Y (rationalProjector P) ≐
  rationalScale P (projectorReadout P Y) (rationalProjector P)`. -/
theorem projector_unit_invariant_readout {P Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant P Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P Y (rationalProjector P) ≐
      rationalScale P (projectorReadout P Y) (rationalProjector P) := by
  have hread := projectorReadout_eq_normalize (Y := Y) hp
  refine packed_vectors_eq_of_entries P _ _ ⟨vectorBody, _, rfl⟩ ⟨scaleBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hp, hinv, hread]
    using [subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector,
      subst_rationalScale, subst_projectorReadout, subst_normalize,
      subst_vectorDenominator, subst_phi, subst_rationalUnitInvariant]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: Γ.map Fm.shift
  let D := vectorDenominator (S P) (S Y)
  have hD : Δ ⊢[PRAAx] le one D := vectorDenominator_pos (S P) (S Y)
  have hphi : Δ ⊢[PRAAx] le one (phi (S P)) := phi_one_le hp
  have hinvZ' : Δ ⊢[PRAAx] unitInvariant scaledNumeratorZB (S P) (pairT (S P) (S Y)) :=
    scaledNumerator_unitInvariant hp hinv
  have hlhs := conv_with_projector_at (Γ := Δ) (Y := S Y) hc
  have hrhs_at := rational_scale_at (S P) (projectorReadout (S P) (S Y))
    (rationalProjector (S P)) c hc
  let n0 := cyclicConv scaledNumeratorZB samples (S P) zero (pairT (S P) (S Y)) (S P)
  let nc := cyclicConv scaledNumeratorZB samples (S P) c (pairT (S P) (S Y)) (S P)
  let q1 := normalize n0 (D * phi (S P))
  let q2 := normalize (signed (S P) c) (S P)
  have hread' : Δ ⊢[PRAAx] projectorReadout (S P) (S Y) ≐ q1 := by
    simpa only [q1, n0, D, cyclicConv, signedDot, shiftRevZB, ZB.sum, ZT.subst, subst_ap2,
      subst_pairT, PTm.subst_zero] using hread
  have hproj_c := rationalProjector_at (S P) c hc
  have hrhs_eq : Δ ⊢[PRAAx] entry (rationalScale (S P) (projectorReadout (S P) (S Y))
      (rationalProjector (S P))) c ≐ multiply q1 q2 :=
    hrhs_at.eqTrans (multiply_congr hread' hproj_c)
  have hscalar := unit_invariant_readout scaledNumeratorZB hp hinvZ' c
  have hmul_norm : Δ ⊢[PRAAx] normalize nc (D * S P) ≐ multiply q1 q2 :=
    wellFormed_eq_of_represents
      (positive_product hD hp)
      (positive_product (positive_product hD hphi) hp)
      (normalize_well_formed nc (D * S P) (positive_product hD hp))
      (multiply_guard q1 q2)
      (normalize_preserves_value nc (D * S P) (positive_product hD hp))
      (represents_multiply q1 q2 n0 (signed (S P) c) (D * phi (S P)) (S P)
        (normalize_preserves_value n0 (D * phi (S P)) (positive_product hD hphi))
        (normalize_preserves_value (signed (S P) c) (S P) hp))
      (by
        apply ZT.derive
        have e := ZT.toZ_eq hscalar
        simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e ⊢
        linear_combination Groth.ι (Q.mk Δ D) * Groth.ι (Q.mk Δ (S P)) * e)
  exact hlhs.eqTrans (hmul_norm.eqTrans hrhs_eq.eqSymm)

/-- Left-multiplied form `E_P * Y ≐ rationalScale P (projectorReadout P Y) E_P`. -/
theorem projector_unit_invariant_readout_left {P Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant P Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (rationalProjector P) Y ≐
      rationalScale P (projectorReadout P Y) (rationalProjector P) :=
  (cyclic_product_comm P (rationalProjector P) Y).eqTrans
    (projector_unit_invariant_readout hp hinv)

/-! ## Conjugation invariance and Gram multiplication on the projected line -/

/-- Cyclic conjugation commutes with `rationalScale` on `E_P`, fixing `rationalScale P α E_P`. -/
theorem rationalProjector_scale_conjugate (P α : PTm n) :
    Γ ⊢[PRAAx] cyclicConjugate P (rationalScale P α (rationalProjector P)) ≐
      rationalScale P α (rationalProjector P) := by
  refine packed_vectors_eq_of_entries P _ _ ⟨_, _, rfl⟩ ⟨scaleBody, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_cyclicConjugate, subst_rationalScale, subst_rationalProjector]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let c : PTm (n + 1) := var 0
  let Δ := lt c (S P) :: Γ.map Fm.shift
  have hp : Δ ⊢[PRAAx] le one (S P) := le_trans (Common.one_le_succ c) hc
  have hp_pos := Common.pos_of_one_le hp
  have hsub_lt := modSub_lt hp_pos zero c
  have h1 := cyclic_conjugate_at (S P) (rationalScale (S P) (S α) (rationalProjector (S P))) c hc
  have h2 := rational_scale_at (S P) (S α) (rationalProjector (S P)) (modSub (S P) zero c) hsub_lt
  have hconj := rationalProjector_conjugate (Γ := Δ) (S P)
  have h3 : Δ ⊢[PRAAx] entry (rationalProjector (S P)) (modSub (S P) zero c) ≐
      entry (rationalProjector (S P)) c := by
    have ec := (entry_congr hconj.eqSymm (.eqRefl c)).eqTrans
      (cyclic_conjugate_at (S P) (rationalProjector (S P)) c hc)
    have wf := normalize_well_formed (Γ := Δ) (signed (S P) (modSub (S P) zero c)) (S P) hp
    have ep := rationalProjector_at (S P) (modSub (S P) zero c) hsub_lt
    have rec_id : Δ ⊢[PRAAx] recode (entry (rationalProjector (S P)) (modSub (S P) zero c)) ≐
        entry (rationalProjector (S P)) (modSub (S P) zero c) :=
      (RationalDivision.recode_eq_of_rationalEq (rationalEq_of_eq ep)).eqTrans
        ((normalize_fixed_point _ wf).eqTrans ep.eqSymm)
    exact rec_id.eqSymm.eqTrans ec.eqSymm
  have h4 := rational_scale_at (S P) (S α) (rationalProjector (S P)) c hc
  have hrec : Δ ⊢[PRAAx]
      recode (entry (rationalScale (S P) (S α) (rationalProjector (S P))) (modSub (S P) zero c)) ≐
        multiply (S α) (entry (rationalProjector (S P)) c) :=
    (RationalDivision.recode_eq_of_rationalEq
      (rationalEq_of_eq (h2.eqTrans (multiply_congr (.eqRefl _) h3)))).eqTrans
      (normalize_fixed_point _ (multiply_guard _ _))
  exact h1.eqTrans (hrec.eqTrans h4.eqSymm)

/-- For any `rationalUnitInvariant` vector `Y` and `P ≥ 1`, cyclic conjugation fixes `E_P * Y`. -/
theorem projector_unit_invariant_conjugate {P Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P) (hinv : Γ ⊢[PRAAx] rationalUnitInvariant P Y) :
    Γ ⊢[PRAAx] cyclicConjugate P (rationalProduct (cyclicTensor P) P (rationalProjector P) Y) ≐
      rationalProduct (cyclicTensor P) P (rationalProjector P) Y := by
  have he := projector_unit_invariant_readout_left hp hinv
  have hconj : Γ ⊢[PRAAx]
      cyclicConjugate P (rationalProduct (cyclicTensor P) P (rationalProjector P) Y) ≐
        cyclicConjugate P (rationalScale P (projectorReadout P Y) (rationalProjector P)) := by
    ipra_congr (cyclicConjugate (var 0) (var 1) : PTm 2) with [.eqRefl P, he]
      using [subst_cyclicConjugate]
  exact hconj.eqTrans
    ((rationalProjector_scale_conjugate P (projectorReadout P Y)).eqTrans he.eqSymm)

/-- Right scalar extraction for `cyclicTensor P` as a packed vector identity. -/
theorem cyclic_product_scale_right (P α X Y : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P X (rationalScale P α Y) ≐
      rationalScale P α (rationalProduct (cyclicTensor P) P X Y) := by
  refine packed_vectors_eq_of_entries P _ _ ⟨vectorBody, _, rfl⟩ ⟨scaleBody, _, rfl⟩ ?_
  ipra_enter [hl] using [subst_rationalProduct, subst_cyclicTensor, subst_rationalScale]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let l : PTm (n + 1) := var 0
  exact (rational_product_scale_right_at (cyclicTensor (S P)) (S P) (S α) (S X) (S Y) l hl).eqTrans
    (rational_scale_at (S P) (S α) (rationalProduct (cyclicTensor (S P)) (S P) (S X) (S Y)) l hl).eqSymm

/-- Left scalar extraction for `cyclicTensor P` as a packed vector identity. -/
theorem cyclic_product_scale_left (P α X Y : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P (rationalScale P α X) Y ≐
      rationalScale P α (rationalProduct (cyclicTensor P) P X Y) := by
  refine (cyclic_product_comm P (rationalScale P α X) Y).eqTrans
    ((cyclic_product_scale_right P α Y X).eqTrans ?_)
  ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl P, .eqRefl α, cyclic_product_comm P Y X]
    using [subst_rationalScale]

/-- Multiplying two scalar multiples `(α · E_P)` and `(β · E_P)` in `cyclicTensor P` yields
`((α * β) · E_P)`. -/
theorem projector_scaled_product (P α β : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P
        (rationalScale P α (rationalProjector P))
        (rationalScale P β (rationalProjector P)) ≐
      rationalScale P (multiply α β) (rationalProjector P) := by
  have h1 := cyclic_product_scale_left (Γ := Γ) P α (rationalProjector P)
    (rationalScale P β (rationalProjector P))
  have h2 := cyclic_product_scale_right (Γ := Γ) P β (rationalProjector P) (rationalProjector P)
  have h3 := rationalProjector_idempotent (Γ := Γ) P
  have hinner : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor P) P (rationalProjector P)
        (rationalScale P β (rationalProjector P)) ≐
      rationalScale P β (rationalProjector P) :=
    h2.eqTrans (by
      ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl P, .eqRefl β, h3] using [subst_rationalScale])
  have houter : Γ ⊢[PRAAx]
      rationalScale P α (rationalProduct (cyclicTensor P) P (rationalProjector P)
        (rationalScale P β (rationalProjector P))) ≐
      rationalScale P α (rationalScale P β (rationalProjector P)) := by
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl P, .eqRefl α, hinner] using [subst_rationalScale]
  have hassoc : Γ ⊢[PRAAx]
      rationalScale P α (rationalScale P β (rationalProjector P)) ≐
        rationalScale P (multiply α β) (rationalProjector P) := by
    refine packed_vectors_eq_of_entries P _ _ ⟨scaleBody, _, rfl⟩ ⟨scaleBody, _, rfl⟩ ?_
    ipra_enter [hl] using [subst_rationalScale, subst_multiply, subst_rationalProjector]
    let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
    let l : PTm (n + 1) := var 0
    exact (rational_scale_at (S P) (S α) (rationalScale (S P) (S β) (rationalProjector (S P))) l hl).eqTrans
      ((multiply_congr (.eqRefl (S α))
        (rational_scale_at (S P) (S β) (rationalProjector (S P)) l hl)).eqTrans
        ((multiply_associative (S α) (S β) _).eqSymm.eqTrans
          (rational_scale_at (S P) (multiply (S α) (S β)) (rationalProjector (S P)) l hl).eqSymm))
  exact h1.eqTrans (houter.eqTrans hassoc)

/-- Gram pairing product of two projected unit-invariant vectors `(E_P * X)` and `(E_P * Y)`:
`(E_P * X) * (E_P * Y) ≐ ((projectorReadout P X * projectorReadout P Y) · E_P)`. -/
theorem projector_unit_invariant_product {P X Y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (hX : Γ ⊢[PRAAx] rationalUnitInvariant P X)
    (hY : Γ ⊢[PRAAx] rationalUnitInvariant P Y) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor P) P
        (rationalProduct (cyclicTensor P) P (rationalProjector P) X)
        (rationalProduct (cyclicTensor P) P (rationalProjector P) Y) ≐
      rationalScale P (multiply (projectorReadout P X) (projectorReadout P Y))
        (rationalProjector P) := by
  have eX := projector_unit_invariant_readout_left hp hX
  have eY := projector_unit_invariant_readout_left hp hY
  have hcongr : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor P) P
        (rationalProduct (cyclicTensor P) P (rationalProjector P) X)
        (rationalProduct (cyclicTensor P) P (rationalProjector P) Y) ≐
      rationalProduct (cyclicTensor P) P
        (rationalScale P (projectorReadout P X) (rationalProjector P))
        (rationalScale P (projectorReadout P Y) (rationalProjector P)) := by
    ipra_congr (rationalProduct (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (cyclicTensor P), .eqRefl P, eX, eY]
      using [subst_rationalProduct]
  exact hcongr.eqTrans
    (projector_scaled_product P (projectorReadout P X) (projectorReadout P Y))

/-- Dividing the zero coordinate of `rationalScale P α (rationalProjector P)` by `(E_P)_0`
recovers `recode α` (`single_place_packets.md` line 217). -/
theorem projectorReadout_of_scale {P α : PTm n} (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] divide (entry (rationalScale P α (rationalProjector P)) zero)
        (entry (rationalProjector P) zero) ≐
      recode α := by
  let e0 := entry (rationalProjector P) zero
  have h0 := rational_scale_at P α (rationalProjector P) zero hp
  have hnz := rationalProjector_zero_nonzero hp
  exact (divide_congr h0 (.eqRefl e0)).eqTrans
    ((divide_multiply_right α e0 e0).eqTrans
      ((multiply_congr (.eqRefl α) (multiply_reciprocal_right e0 hnz)).eqTrans
        (multiply_one_right α)))

#print axioms rationalProjector_at
#print axioms rationalProjector_represents
#print axioms rationalProjector_zero
#print axioms rationalProjector_zero_nonzero
#print axioms rationalProjector_period_one
#print axioms rationalProjector_conjugate
#print axioms rationalProjector_unit_at
#print axioms rationalProjector_idempotent
#print axioms subgroupAverage_at
#print axioms subgroupAverage_represents
#print axioms rationalProjector_annihilate_subgroup_left
#print axioms rationalProjector_annihilate_subgroup_right
#print axioms scaledNumerator_unitInvariant
#print axioms projectorReadout_eq_normalize
#print axioms coordinateMobiusReadout_eq_projectorReadout
#print axioms divisorMobiusReadout_eq_projectorReadout
#print axioms projector_unit_invariant_readout
#print axioms projector_unit_invariant_readout_left
#print axioms rationalProjector_scale_conjugate
#print axioms projector_unit_invariant_conjugate
#print axioms cyclic_product_scale_right
#print axioms cyclic_product_scale_left
#print axioms projector_scaled_product
#print axioms projector_unit_invariant_product
#print axioms projectorReadout_of_scale

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
