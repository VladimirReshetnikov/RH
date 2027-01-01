import IPRADerivations.Algebra.FiniteFields.FiniteFieldAllowedPacketBudget
import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitExponentLabels
import IPRADerivations.Algebra.FiniteFields.Annihilators.Existence
import IPRADerivations.Algebra.FiniteFields.Words.Generator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusOrbitOrthogonality
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PacketGramReadout
import IPRADerivations.Algebra.FiniteAlgebra.CyclicPeriodEmbedding
import IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilation
import IPRADerivations.Combinatorics.FrameMoments.Norm

/-! # Concrete cyclic-vector-valued `tauVec` functions on `GL_m(𝔽_p)`

General finite-field / cyclic-algebra construction (`0` direct or transitive `GRH/` file
imports; `0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`; default
`maxHeartbeats`) formalizing the single-block cuspidal/Green `τ_b` functions of
`single_place_packets.md` §§"Irreducible factors and cyclic sums" inside `Prf PRAAx`:

1. **Section 1 — Exponent-labeled minimal-polynomial orbits in `𝔽_{p^m}`**:
   - `expDegree`, `expLower`, `expLabel`, `expLabel_valid`, `expLabel_at_zero`,
     `expLabel_ne_linear_one_of_pos`, `expLabel_period`, `gcd_prime_wordSize_eq_one`,
     `expLabel_sum_over_fiber`, `periodic_orbit_sum_mul`.
2. **Section 2 — Concrete cyclic-vector-valued `tauVec` on `GL_m(𝔽_p)`**:
   - `tauCoordTermZB`, `tauSignedCoord`, `tauVec`, `tauVec_at`, `tauVec_represents`,
     `tauVec_at_unit`, `tauVec_conjugate_eq`, `tauVec_zero_of_not_isGL`,
     `tauVec_dilate`, `tauVec_frob_shift`.
3. **Section 3 — Parabolic invariance / two-block & right-coset cancellations**:
   - `triTauParam`, `triTauBody`, `triTauBody_at`, `tauVec_twoBlock_cancel`,
     `rightCosetTauParam`, `rightCosetTauBody`, `rightCosetTauBody_at`,
     `tauVec_weighted_right_coset_cancel`.
4. **Section 4 — Cyclic pairing, Frobenius-orbit orthogonality, and canonical `tauVec`**:
   - `tauVecParam`, `tauVecBody`, `tauVecBody_at`, `tauVec_prod_conjugate_at`,
     `tauVec_cyclicPairingSum_eq_frobShiftVec`,
     `tauVec_embed_cyclicPairingSum_mul_projector`,
     `tauVec_orthonormal_same_orbit`, `tauVec_orthogonal_diff_orbit`,
     `canonicalTauVec`, `canonicalTauParam`, `tauVec_canonical_exists`,
     `canonicalTauVec_embed_cyclicPairingSum_mul_projector`.
-/

set_option autoImplicit false

open private zt_eq_refl zt_eq_symm zt_eq_trans zt_mul_congr zt_eq_mul_zero_right
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldInducedFlagFunctions
open private natCode_zero_eq_scalarZero natCode_nonzero_of_one_le
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldAllowedPacketBudget
open private rationalScale_zero_vec rationalScale_mul_scale
  from IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PacketGramReadout
open private frobShiftSumBody frobShiftSumBody_at frobMatchBody frobMatchBody_at
  from IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.FrobeniusOrbitOrthogonality
open private cyclicHitBody cyclicHitBody_at
  from IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CyclicOrthogonality

namespace LeanProofs.IPRA.Algebra.FiniteFields.TauFunctions

open_ipra
open LeanProofs.IPRA.Common (one_le_two one_le_mul pos_of_one_le one_le_of_pos mul_one_right le_of_lt_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
  (valid subst_valid generator subst_generator maximal subst_maximal
   power subst_power power_mem initial first_valid cyclic)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleSearch
  (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
  (degree subst_degree lower subst_lower degreeCode lowerCode label
   relation subst_relation relation_at field unit divides at_identity
   exponents exponent_at label_at label_hit label_miss label_on_orbit
   enumeration period)
open LeanProofs.IPRA.Algebra.FiniteFields
  (primaryValue subst_primaryValue primary_off primary_unit
   primarySupport primarySupport_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (inverseResidue subst_inverseResidue inverse_residue_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size unit subst_unit unit_lt mul subst_mul conjugate subst_conjugate
   frameTest subst_frameTest basisChange triangular subst_triangular)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
  (reduced subst_reduced)
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (sign subst_sign alternatingProduct sign_square)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (glOrder subst_glOrder)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular (isGL)
open LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
  (primary_conjugate_eq primary_distinct_mul_zero primary_twoBlock_weighted_cancel
   primary_weighted_right_coset_cancel)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization
  (primarySqZB primarySqZB_val primary_raw_sq_sum_cleared)
open LeanProofs.IPRA.Algebra.FiniteFields.StandardFlag
  (primaryValue_at_unit_linear_one primaryValue_at_unit_other)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (conjUnipotent subst_conjUnipotent)
open LeanProofs.IPRA.Algebra.FiniteFields.AllowedPacketBudget
  (ztToRat subst_ztToRat ztToRatBody ztToRatBody_at ztToRat_wellFormed ztToRat_ofNat ztToRat_zero
   ztToRat_congr ztToRat_add ztToRat_mul ztToRat_sum ztToRat_of_cleared_eq)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (cyclicPairingSum subst_cyclicPairingSum cyclicPairingBody
   cyclicHitCount subst_cyclicHitCount
   rationalProjector subst_rationalProjector cyclic_product_scale_right
   frobShiftSum frobShiftVec subst_frobShiftVec frobShiftVec_at frobShiftVec_mul_projector
   frobMatchCount subst_frobMatchCount frobMatchCount_eq_zero_of_all_ne frobMatchCount_eq_one_of_full_orbit)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub modSub_lt rem_add_modSub rem_idem rem_cancel_left)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' dvd_trans' eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases ex_elim ex_none eqb_cases eq_of_eqb one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (misses)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (represents subst_represents add subst_add multiply subst_multiply recode subst_recode)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr multiply_congr multiply_commutative multiply_associative)
open LeanProofs.IPRA.Analysis.RationalDivision
  (reciprocal divide rationalEq_of_eq recode_eq_of_rationalEq multiply_one_left multiply_reciprocal_left)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (subst_normalize normalize_preserves_value)
open LeanProofs.IPRA.Analysis.RationalNormalForm (normalize_fixed_point normalize_well_formed)
open LeanProofs.IPRA.Analysis.RationalSignedInteger
  (natCode subst_natCode natCode_congr natCode_multiply normalize_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev wordSize (p m : PTm n) : PTm n :=
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.size p m

private abbrev minData (p m H g : PTm n) : PTm n :=
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.data p m H g

private abbrev minIndices (p m e : PTm n) : PTm n :=
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.indices p m e

/-! ## Local helpers -/

private theorem subst_wordSize {k r : ℕ} (σ : Fin k → PTm r) (p m : PTm k) :
    Syn.subst σ (wordSize p m) = wordSize (Syn.subst σ p) (Syn.subst σ m) :=
  LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.subst_size σ p m

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_rem {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw]

private theorem subst_eqb_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (eqb a b) = eqb (Syn.subst σ a) (Syn.subst σ b) :=
  subst_eqb σ a b

private theorem subst_inst_up_shift {k : ℕ} (a : PTm (k + 1)) (t : PTm k) :
    Syn.subst (Syn.inst a) (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) t)) =
      Syn.subst (fun i => var i.succ) t := by
  simp only [Syn.subst_subst]
  congr 1



private theorem congrPw {a a' m m' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] pw a m ≐ pw a' m' :=
  congrAp2 powF hm ha

private theorem congrEqb {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] eqb a b ≐ eqb a' b' :=
  .orE (eq_or_ne a b)
    ((eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq (ha.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans hb.wk))).eqSymm)
    ((eqb_of_ne Prf.hyp0).eqTrans (eqb_of_ne (.impI (Prf.hyp1.impE (ha.wk.wk.eqTrans (Prf.hyp0.eqTrans hb.wk.wk.eqSymm))))).eqSymm)

private theorem rem_lt_local {a M : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] lt (rem a M) M :=
  (div_mod_at (x := a) hM).andE₂

private theorem natCode_well_formed (a : PTm n) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (natCode a) := by
  have hwf := ztToRat_wellFormed (Γ := Γ) (ZT.ofNat a)
  ipra_rw [ztToRat_ofNat a] at hwf using [RationalNormalForm.subst_wellFormed]
  exact hwf

private theorem zt_eq_add_congr {a₁ a₂ b₁ b₂ : ZT n}
    (h₁ : Γ ⊢[PRAAx] ZT.eq a₁ a₂) (h₂ : Γ ⊢[PRAAx] ZT.eq b₁ b₂) :
    Γ ⊢[PRAAx] ZT.eq (a₁ + b₁) (a₂ + b₂) :=
  ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_eq h₁, ZT.toZ_eq h₂])

private theorem zt_ofNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) :=
  ZT.derive (by simp only [ZT.toZ_ofNat, natEq h])

private theorem zt_eq_of_ztToRat_eq {z₁ z₂ : ZT n}
    (h : Γ ⊢[PRAAx] ztToRat z₁ ≐ ztToRat z₂) :
    Γ ⊢[PRAAx] ZT.eq z₁ z₂ := by
  have hr1 : Γ ⊢[PRAAx] represents (RationalIntegerNormalization.normalize z₁ one) z₁ one :=
    normalize_preserves_value z₁ one (le_refl one)
  have hr2 : Γ ⊢[PRAAx] represents (RationalIntegerNormalization.normalize z₂ one) z₂ one :=
    normalize_preserves_value z₂ one (le_refl one)
  have hnorm : Γ ⊢[PRAAx] RationalIntegerNormalization.normalize z₁ one ≐
      RationalIntegerNormalization.normalize z₂ one :=
    (normalize_one z₁).eqTrans (h.eqTrans (normalize_one z₂).eqSymm)
  have hr2' : Γ ⊢[PRAAx] represents (RationalIntegerNormalization.normalize z₁ one) z₂ one := by
    ipra_rw [hnorm] using [RationalArithmetic.subst_represents]
    exact hr2
  have h1 := GaussianDominantPairAlgebra.scalar_representation_cross
    (RationalIntegerNormalization.normalize z₁ one) z₁ z₂ one one hr1 hr2'
  exact ZT.derive (by
    have hz := ZT.toZ_eq h1
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one, _root_.mul_one] at hz
    exact hz)

private theorem zt_sum_zero (f : ZB) (x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (f.sum zero x) (ZT.ofNat zero) :=
  ZT.derive (by
    have hp0 := natEq (sum_zero (Γ := Γ) f.pos x)
    have hn0 := natEq (sum_zero (Γ := Γ) f.neg x)
    simp only [ZB.sum, ZT.ofNat, ZT.toZ, hp0, hn0, Q.mk_zero, map_zero, sub_self])

private theorem zt_sum_succ (f : ZB) (k x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (succ k) x) (f.sum k x + f.val k x) :=
  ZT.derive (by
    have hpos := natEq (sum_succ (Γ := Γ) f.pos k x)
    have hneg := natEq (sum_succ (Γ := Γ) f.neg k x)
    rw [ZT.toZ_add]
    simp only [ZB.sum, ZB.val, ZT.toZ, inst2, hpos, hneg, Q.mk_add, map_add]
    ring)

private theorem zt_sum_congr_bounded (f g : ZB) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (g.sum N y) :=
  ZT.derive (ZB.toZ_sum_congr f g x y N h)

private theorem zt_sum_eq_zero_of_all_zero (f : ZB) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (ZT.ofNat zero) := by
  have hgen : ∀ (K : PTm n), Γ ⊢[PRAAx] le K N ⟶ ZT.eq (f.sum K x) (ZT.ofNat zero) := by
    intro K
    ipra_induct K using [Fm.subst_imp, subst_le, ZT.subst_eq, ZB.subst_sum, ZT.subst_ofNat]
    · exact .impI (zt_sum_zero f x)
    · ipra_step [ih] with [h] using [Fm.subst_imp, subst_le, ZT.subst_eq, ZB.subst_sum,
        ZT.subst_ofNat, Fm.subst_all, subst_lt, ZB.subst_val]
      ipra_scope k sh Δ0 shifting [x]
      refine .impI ?_
      let N' := sh N
      let Δ := le (succ k) N' :: Δ0
      have hlt_k : Δ ⊢[PRAAx] lt k N' := Prf.hyp0
      have hle_k : Δ ⊢[PRAAx] le k N' := le_trans (le_succ_self k) hlt_k
      have hih' := (Prf.wk (ψ := le (succ k) N') ih).impE hle_k
      have hq := Prf.allE k (Prf.wk (ψ := le (succ k) N') h)
      simp only [Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat,
        Syn.subst_var, Syn.inst_zero, subst_inst_up_shift, PTm.subst_zero] at hq
      have hq' : Δ ⊢[PRAAx] lt k N' ⟶ ZT.eq (f.val k x') (ZT.ofNat zero) := hq
      have hk0 : Δ ⊢[PRAAx] ZT.eq (f.val k x') (ZT.ofNat zero) := hq'.impE hlt_k
      refine zt_eq_trans (zt_sum_succ f k x') (zt_eq_trans (zt_eq_add_congr hih' hk0) ?_)
      exact ZT.derive (by
        simp only [InductTactics.ztShift, ZT.subst_ofNat, PTm.subst_zero]
        rw [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero])
  exact (hgen N).impE (le_refl N)

private theorem zt_sum_eq_single {f : ZB} {N k x : PTm n}
    (hk : Γ ⊢[PRAAx] lt k N)
    (hother : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (var 0 ≐ Syn.shift k) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum N x) (f.val k x) := by
  have hsp : Γ ⊢[PRAAx] N ≐ k + one + monus N (succ k) :=
    (eq_add_of_le hk).eqTrans (by ipra_ring)
  have hpos_sp := (congrAp2 (sumF f.pos) hsp (.eqRefl x)).eqTrans
    (sum_split₃ f.pos k one (monus N (succ k)) x)
  have hneg_sp := (congrAp2 (sumF f.neg) hsp (.eqRefl x)).eqTrans
    (sum_split₃ f.neg k one (monus N (succ k)) x)
  have h1 : Γ ⊢[PRAAx] ZT.eq (f.sum k x) (ZT.ofNat zero) := by
    refine zt_sum_eq_zero_of_all_zero f k x ?_
    ipra_enter [hj] with [hk, hother] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat]
    let Δj := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
    have hlt_N : Δj ⊢[PRAAx] lt (var 0) (Syn.shift N) := le_trans hj (le_of_lt hk)
    have hne : Δj ⊢[PRAAx] neg (var 0 ≐ Syn.shift k) :=
      .impI (lt_irrefl (Syn.shift k) .bot (le_congr (congrSucc Prf.hyp0) (.eqRefl _) hj.wk))
    have hq := Prf.allE (var 0) hother
    simp only [neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt, ZT.subst_eq,
      ZB.subst_val, ZT.subst_ofNat, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift, PTm.subst_zero] at hq
    exact (hq.impE hlt_N).impE hne
  have h2 : Γ ⊢[PRAAx] ZT.eq ((ZB.mk (offB f.pos) (offB f.neg)).sum one (pairT k x)) (f.val k x) := by
    apply ZT.derive
    have hp := natEq (sum_singleton (Γ := Γ) (offB f.pos) (pairT k x))
    have hn := natEq (sum_singleton (Γ := Γ) (offB f.neg) (pairT k x))
    have hp' : Γ ⊢[PRAAx] inst2 (offB f.pos) zero (pairT k x) ≐ inst2 f.pos k x := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact congrInst2 f.pos ((congrAdd (fst_pair k x) (.eqRefl zero)).eqTrans (add_zero k)) (snd_pair k x)
    have hn' : Γ ⊢[PRAAx] inst2 (offB f.neg) zero (pairT k x) ≐ inst2 f.neg k x := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact congrInst2 f.neg ((congrAdd (fst_pair k x) (.eqRefl zero)).eqTrans (add_zero k)) (snd_pair k x)
    simp only [ZB.sum, ZB.val, ZT.toZ, hp, hn, natEq hp', natEq hn']
  have h3 : Γ ⊢[PRAAx] ZT.eq
      ((ZB.mk (offB f.pos) (offB f.neg)).sum (monus N (succ k)) (pairT (k + one) x))
      (ZT.ofNat zero) := by
    refine zt_sum_eq_zero_of_all_zero (ZB.mk (offB f.pos) (offB f.neg)) (monus N (succ k)) (pairT (k + one) x) ?_
    ipra_enter [hj] with [hk, hother] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, subst_pairT]
    let j : PTm (n + 1) := var 0
    let Δj := lt j (monus (Syn.shift N) (succ (Syn.shift k))) :: Γ.map Fm.shift
    have hl : Δj ⊢[PRAAx] succ (Syn.shift k + one + j) ≐ succ (Syn.shift k) + succ j := by ipra_ring
    have hlt_N : Δj ⊢[PRAAx] lt (Syn.shift k + one + j) (Syn.shift N) :=
      le_congr hl.eqSymm (eq_add_of_le hk).eqSymm (add_le_add_left (succ (Syn.shift k)) hj)
    have hgt : Δj ⊢[PRAAx] lt (Syn.shift k) (Syn.shift k + one + j) :=
      le_of_eq_add (d := j) (by ipra_ring)
    have hne : Δj ⊢[PRAAx] neg (Syn.shift k + one + j ≐ Syn.shift k) :=
      .impI (lt_irrefl (Syn.shift k) .bot (le_congr (.eqRefl _) Prf.hyp0 hgt.wk))
    have hq := Prf.allE (Syn.shift k + one + j) hother
    simp only [neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt, ZT.subst_eq,
      ZB.subst_val, ZT.subst_ofNat, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift, PTm.subst_zero] at hq
    have hoff : Δj ⊢[PRAAx] ZT.eq
        ((ZB.mk (offB f.pos) (offB f.neg)).val j (pairT (Syn.shift k + one) (Syn.shift x)))
        (f.val (Syn.shift k + one + j) (Syn.shift x)) := by
      apply ZT.derive
      have hp1 := congrInst2 (Γ := Δj) f.pos
        (congrAdd (fst_pair (Syn.shift k + one) (Syn.shift x)) (.eqRefl j))
        (snd_pair (Syn.shift k + one) (Syn.shift x))
      have hn1 := congrInst2 (Γ := Δj) f.neg
        (congrAdd (fst_pair (Syn.shift k + one) (Syn.shift x)) (.eqRefl j))
        (snd_pair (Syn.shift k + one) (Syn.shift x))
      have hpeq : Syn.subst ![j, pairT (Syn.shift k + one) (Syn.shift x)] (offB f.pos) =
          inst2 f.pos (fstT (pairT (Syn.shift k + one) (Syn.shift x)) + j) (sndT (pairT (Syn.shift k + one) (Syn.shift x))) := by
        simp only [offB, inst2, Syn.subst_subst]
        congr 1; funext i; fin_cases i <;> simp [PTm.subst_add, subst_fstT, subst_sndT]
      have hneq : Syn.subst ![j, pairT (Syn.shift k + one) (Syn.shift x)] (offB f.neg) =
          inst2 f.neg (fstT (pairT (Syn.shift k + one) (Syn.shift x)) + j) (sndT (pairT (Syn.shift k + one) (Syn.shift x))) := by
        simp only [offB, inst2, Syn.subst_subst]
        congr 1; funext i; fin_cases i <;> simp [PTm.subst_add, subst_fstT, subst_sndT]
      change ZT.toZ Δj (ZT.mk (Syn.subst ![j, pairT (Syn.shift k + one) (Syn.shift x)] (offB f.pos))
        (Syn.subst ![j, pairT (Syn.shift k + one) (Syn.shift x)] (offB f.neg))) = _
      rw [hpeq, hneq]
      simp only [ZB.val, ZT.toZ, natEq hp1, natEq hn1]
    exact zt_eq_trans hoff ((hq.impE hlt_N).impE hne)
  apply ZT.derive
  have h1Z := ZT.toZ_eq h1
  have h2Z := ZT.toZ_eq h2
  have h3Z := ZT.toZ_eq h3
  simp only [ZB.sum, ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, sub_zero] at h1Z h2Z h3Z ⊢
  rw [natEq hpos_sp, natEq hneg_sp]
  simp only [Q.mk_add, map_add]
  linear_combination h1Z + h2Z + h3Z

private theorem sum_eq_one_of_unique_hit {f : PTm 2} {N k x : PTm n}
    (hk : Γ ⊢[PRAAx] lt k N)
    (hhit : Γ ⊢[PRAAx] inst2 f k x ≐ one)
    (hother : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (var 0 ≐ Syn.shift k) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ one := by
  have hsp : Γ ⊢[PRAAx] N ≐ k + one + monus N (succ k) :=
    (eq_add_of_le hk).eqTrans (by ipra_ring)
  have hsp3 := (congrAp2 (sumF f) hsp (.eqRefl x)).eqTrans
    (sum_split₃ f k one (monus N (succ k)) x)
  have h1 : Γ ⊢[PRAAx] ap2 (sumF f) k x ≐ zero := by
    refine sum_zero_of_bounded f x k ?_
    ipra_enter [hj] with [hk, hother] using [subst_inst2]
    let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
    have hlt_N : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := le_trans hj (le_of_lt hk)
    have hne : Δ ⊢[PRAAx] neg (var 0 ≐ Syn.shift k) :=
      .impI (lt_irrefl (Syn.shift k) .bot (le_congr (congrSucc Prf.hyp0) (.eqRefl _) hj.wk))
    have hq := Prf.allE (var 0) hother
    simp only [Fm.subst_imp, subst_lt, neg, Fm.subst_bot, Fm.subst_eq, subst_inst2,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
    have hq' : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
        inst2 f (var 0) (Syn.shift x) ≐ zero := by
      simpa only [Δ, Syn.shift, PTm.subst_zero, neg] using hq
    exact (hq'.impE hlt_N).impE hne
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (offB f)) one (pairT k x) ≐ one := by
    refine (sum_singleton (offB f) (pairT k x)).eqTrans ?_
    simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
      PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (congrInst2 f ((congrAdd (fst_pair k x) (.eqRefl zero)).eqTrans (add_zero k))
      (snd_pair k x)).eqTrans hhit
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (offB f)) (monus N (succ k)) (pairT (k + one) x) ≐ zero := by
    refine sum_zero_of_bounded (offB f) (pairT (k + one) x) (monus N (succ k)) ?_
    ipra_enter [hj] with [hk, hother] using [subst_inst2, subst_pairT]
    let j : PTm (n + 1) := var 0
    let Δ := lt j (monus (Syn.shift N) (succ (Syn.shift k))) :: Γ.map Fm.shift
    have hl : Δ ⊢[PRAAx] succ (Syn.shift k + one + j) ≐ succ (Syn.shift k) + succ j := by ipra_ring
    have hlt_N : Δ ⊢[PRAAx] lt (Syn.shift k + one + j) (Syn.shift N) :=
      le_congr hl.eqSymm (eq_add_of_le hk).eqSymm (add_le_add_left (succ (Syn.shift k)) hj)
    have hgt : Δ ⊢[PRAAx] lt (Syn.shift k) (Syn.shift k + one + j) :=
      le_of_eq_add (d := j) (by ipra_ring)
    have hne : Δ ⊢[PRAAx] neg (Syn.shift k + one + j ≐ Syn.shift k) :=
      .impI (lt_irrefl (Syn.shift k) .bot (le_congr (.eqRefl _) Prf.hyp0 hgt.wk))
    have hq := Prf.allE (Syn.shift k + one + j) hother
    simp only [Fm.subst_imp, subst_lt, neg, Fm.subst_bot, Fm.subst_eq, subst_inst2,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
    have hq' : Δ ⊢[PRAAx] lt (Syn.shift k + one + j) (Syn.shift N) ⟶
        neg (Syn.shift k + one + j ≐ Syn.shift k) ⟶
        inst2 f (Syn.shift k + one + j) (Syn.shift x) ≐ zero := by
      simpa only [Δ, Syn.shift, PTm.subst_zero, neg] using hq
    have hoff : Δ ⊢[PRAAx] inst2 (offB f) j (pairT (Syn.shift k + one) (Syn.shift x)) ≐
        inst2 f (Syn.shift k + one + j) (Syn.shift x) := by
      simp only [offB, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
        PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact congrInst2 f (congrAdd (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)
    exact hoff.eqTrans ((hq'.impE hlt_N).impE hne)
  exact hsp3.eqTrans ((congrAdd (congrAdd h1 h2) h3).eqTrans
    ((congrAdd (zero_add one) (.eqRefl zero)).eqTrans (add_zero one)))

private theorem rem_zero_eq {M : PTm n} (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rem zero M ≐ zero :=
  (Division.div_mod_of_lt (pos_of_one_le hM) hM).andE₂

private theorem rem_mul_unit_cancel {M u x y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (heq : Γ ⊢[PRAAx] rem (u * x) M ≐ rem (u * y) M) :
    Γ ⊢[PRAAx] rem x M ≐ rem y M := by
  have hMp := pos_of_one_le hM
  have hinv := inverse_residue_mul u M hMp hu
  have hmul := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
    (x := inverseResidue u M) (y := inverseResidue u M)
    (x' := u * x) (y' := u * y) (.eqRefl _) heq
  have hstep (t : PTm n) : Γ ⊢[PRAAx] rem (inverseResidue u M * (u * t)) M ≐ rem t M := by
    have ha : Γ ⊢[PRAAx] inverseResidue u M * (u * t) ≐ (inverseResidue u M * u) * t := by ipra_ring
    have hm1 := Foundations.ChineseRemainder.rem_mul_congr_both (Γ := Γ) hMp
      (x := inverseResidue u M * u) (y := one) (x' := t) (y' := t)
      hinv (.eqRefl _)
    exact (congrAp2 remF ha (.eqRefl M)).eqTrans (hm1.eqTrans (congrAp2 remF (one_mul t) (.eqRefl M)))
  exact (hstep x).eqSymm.eqTrans (hmul.eqTrans (hstep y))

private theorem wordSize_pos {p m : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (wordSize p m) := by
  have h1p : Γ ⊢[PRAAx] le one p := le_trans one_le_two hp
  have hs : Γ ⊢[PRAAx] pw p m ≐ p * pw p (pred m) :=
    (congrPw (.eqRefl p) (pos_of_one_le hm)).eqTrans ((pw_succ p (pred m)).eqTrans (mul_comm _ _))
  have hpm : Γ ⊢[PRAAx] le p (pw p m) :=
    le_congr (mul_one_right p) hs.eqSymm (mul_le_mul_left p (pw_one_le h1p (pred m)))
  exact Common.one_le_monus_of_lt _ _ (lt_of_lt_of_le hp hpm)

private theorem gcd_prime_wordSize_eq_one {p m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] gcd p (wordSize p m) ≐ one := by
  have h1p : Γ ⊢[PRAAx] le one p := le_trans one_le_two hp.andE₁
  have hpm1 : Γ ⊢[PRAAx] le one (pw p m) := pw_one_le h1p m
  have hsize_add : Γ ⊢[PRAAx] wordSize p m + one ≐ pw p m :=
    (add_comm (monus (pw p m) one) one).eqTrans (eq_add_of_le hpm1).eqSymm
  have hpw_split : Γ ⊢[PRAAx] pw p m ≐ p * pw p (pred m) :=
    (congrPw (.eqRefl p) (pos_of_one_le hm)).eqTrans ((pw_succ p (pred m)).eqTrans (mul_comm _ _))
  let d := gcd p (wordSize p m)
  have hM_pos : Γ ⊢[PRAAx] le one (wordSize p m) := wordSize_pos hp.andE₁ hm
  have hd_pos_eq : Γ ⊢[PRAAx] d ≐ succ (pred d) :=
    Gcd.gcd_positive_of_right (pos_of_one_le hM_pos)
  have hd_pos : Γ ⊢[PRAAx] le one d := one_le_of_pos hd_pos_eq
  have hd_both := gcd_dvd_at (a := p) (b := wordSize p m) hd_pos_eq
  have hd_p : Γ ⊢[PRAAx] dvd d p := hd_both.andE₁
  have hd_M : Γ ⊢[PRAAx] dvd d (wordSize p m) := hd_both.andE₂
  have hp_dvd_pw : Γ ⊢[PRAAx] dvd p (pw p m) :=
    dvd_of_eq' (pos_of_one_le h1p) hpw_split
  have hd_pw : Γ ⊢[PRAAx] dvd d (pw p m) :=
    dvd_trans_all hd_p hp_dvd_pw
  have hd_sum : Γ ⊢[PRAAx] dvd d (one + wordSize p m) :=
    dvd_congr ((add_comm one (wordSize p m)).eqTrans hsize_add).eqSymm hd_pw
  have hd_1 : Γ ⊢[PRAAx] dvd d one := dvd_sub_all hd_sum hd_M
  exact le_antisymm (dvd_le_of_pos hd_1 (pos_of_one_le (le_refl one))) hd_pos

private def mulModBody : PTm 2 := rem (var 0 * sndT (var 1)) (fstT (var 1))
private def invMulModBody : PTm 2 :=
  rem (var 0 * inverseResidue (sndT (var 1)) (fstT (var 1))) (fstT (var 1))

private theorem mulModBody_at (M u e : PTm n) :
    Γ ⊢[PRAAx] inst2 mulModBody e (pairT M u) ≐ rem (e * u) M := by
  ipra_eval [mulModBody, subst_rem]

private theorem invMulModBody_at (M u e : PTm n) :
    Γ ⊢[PRAAx] inst2 invMulModBody e (pairT M u) ≐ rem (e * inverseResidue u M) M := by
  ipra_eval [invMulModBody, subst_rem]

private theorem mulMod_permutes {M u : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] RationalPermutationSum.permutes mulModBody invMulModBody M (pairT M u) := by
  have hMp := pos_of_one_le hM
  have hinv := inverse_residue_mul u M hMp hu
  have hr1 : Γ ⊢[PRAAx] GaussianRationalPermutationSum.boundedRange mulModBody M (pairT M u) := by
    unfold GaussianRationalPermutationSum.boundedRange
    ipra_enter [he] with [hMp] using [subst_lt, subst_inst2, subst_pairT]
    exact lt_congr (mulModBody_at _ _ _).eqSymm (.eqRefl _) (rem_lt_local hMp)
  have hr2 : Γ ⊢[PRAAx] GaussianRationalPermutationSum.boundedRange invMulModBody M (pairT M u) := by
    unfold GaussianRationalPermutationSum.boundedRange
    ipra_enter [he] with [hMp] using [subst_lt, subst_inst2, subst_pairT]
    exact lt_congr (invMulModBody_at _ _ _).eqSymm (.eqRefl _) (rem_lt_local hMp)
  have hi1 : Γ ⊢[PRAAx] GaussianRationalPermutationSum.inverseLaw mulModBody invMulModBody M (pairT M u) := by
    unfold GaussianRationalPermutationSum.inverseLaw
    ipra_enter [he] with [hMp, hinv] using [subst_lt, subst_inst2, subst_pairT]
    let e : PTm (n + 1) := var 0
    let M' := Syn.shift M; let u' := Syn.shift u
    refine (congrInst2 invMulModBody (mulModBody_at M' u' e) (.eqRefl _)).eqTrans ?_
    refine (invMulModBody_at M' u' (rem (e * u') M')).eqTrans ?_
    have hm1 := Foundations.ChineseRemainder.rem_mul_congr_both hMp
      (x := rem (e * u') M') (y := e * u')
      (x' := inverseResidue u' M') (y' := inverseResidue u' M')
      (rem_idem hMp) (.eqRefl _)
    have ha : (lt e M' :: Γ.map Fm.shift) ⊢[PRAAx] (e * u') * inverseResidue u' M' ≐
        (inverseResidue u' M' * u') * e := by ipra_ring
    have hinv' : (lt e M' :: Γ.map Fm.shift) ⊢[PRAAx] rem (inverseResidue u' M' * u') M' ≐ rem one M' := by
      simpa only [M', u', Syn.shift, subst_rem, PTm.subst_mul, subst_inverseResidue] using hinv
    have hm2 := Foundations.ChineseRemainder.rem_mul_congr_both hMp
      (x := inverseResidue u' M' * u') (y := one)
      (x' := e) (y' := e) hinv' (.eqRefl _)
    exact hm1.eqTrans ((congrAp2 remF ha (.eqRefl M')).eqTrans
      (hm2.eqTrans ((congrAp2 remF (one_mul e) (.eqRefl M')).eqTrans
        (Division.div_mod_of_lt hMp he).andE₂)))
  have hi2 : Γ ⊢[PRAAx] GaussianRationalPermutationSum.inverseLaw invMulModBody mulModBody M (pairT M u) := by
    unfold GaussianRationalPermutationSum.inverseLaw
    ipra_enter [he] with [hMp, hinv] using [subst_lt, subst_inst2, subst_pairT]
    let e : PTm (n + 1) := var 0
    let M' := Syn.shift M; let u' := Syn.shift u
    refine (congrInst2 mulModBody (invMulModBody_at M' u' e) (.eqRefl _)).eqTrans ?_
    refine (mulModBody_at M' u' (rem (e * inverseResidue u' M') M')).eqTrans ?_
    have hm1 := Foundations.ChineseRemainder.rem_mul_congr_both hMp
      (x := rem (e * inverseResidue u' M') M') (y := e * inverseResidue u' M')
      (x' := u') (y' := u') (rem_idem hMp) (.eqRefl _)
    have ha : (lt e M' :: Γ.map Fm.shift) ⊢[PRAAx] (e * inverseResidue u' M') * u' ≐
        (inverseResidue u' M' * u') * e := by ipra_ring
    have hinv' : (lt e M' :: Γ.map Fm.shift) ⊢[PRAAx] rem (inverseResidue u' M' * u') M' ≐ rem one M' := by
      simpa only [M', u', Syn.shift, subst_rem, PTm.subst_mul, subst_inverseResidue] using hinv
    have hm2 := Foundations.ChineseRemainder.rem_mul_congr_both hMp
      (x := inverseResidue u' M' * u') (y := one)
      (x' := e) (y' := e) hinv' (.eqRefl _)
    exact hm1.eqTrans ((congrAp2 remF ha (.eqRefl M')).eqTrans
      (hm2.eqTrans ((congrAp2 remF (one_mul e) (.eqRefl M')).eqTrans
        (Division.div_mod_of_lt hMp he).andE₂)))
  exact .andI hr1 (.andI hr2 (.andI hi1 hi2))

private theorem zt_sum_mulMod_reindex (f : ZB) {M u x : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    let fp : ZB := ⟨inst2 f.pos (rem (var 0 * fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1))),
                    inst2 f.neg (rem (var 0 * fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))⟩
    Γ ⊢[PRAAx] ZT.eq (f.sum M x) (fp.sum M (pairT u (pairT M x))) := by
  intro fp
  have hperm := mulMod_permutes hM hu
  have hrat := RationalPermutationSum.sum_eq (f := ztToRatBody f)
    (g := ztToRatBody fp) (y := pairT u (pairT M x)) hperm (by
      unfold RationalPermutationSum.reindexes
      ipra_enter [_he] using [subst_lt, subst_inst2, subst_pairT]
      let e : PTm (n + 1) := var 0
      let M' := Syn.shift M; let u' := Syn.shift u; let x' := Syn.shift x
      let Δe := lt e M' :: Γ.map Fm.shift
      have hm := mulModBody_at (Γ := Δe) M' u' e
      have hL := (congrInst2 (ztToRatBody f) hm (.eqRefl x')).eqTrans
        (ztToRatBody_at f (rem (e * u') M') x')
      have hR : Δe ⊢[PRAAx] inst2 (ztToRatBody fp) e (pairT u' (pairT M' x')) ≐
          ztToRat (f.val (rem (e * u') M') x') := by
        refine (ztToRatBody_at fp e (pairT u' (pairT M' x'))).eqTrans (ztToRat_congr (ZT.derive ?_))
        have heu := fst_pair (Γ := Δe) u' (pairT M' x')
        have heM := (congrFst (snd_pair (Γ := Δe) u' (pairT M' x'))).eqTrans (fst_pair M' x')
        have hex := (congrSnd (snd_pair (Γ := Δe) u' (pairT M' x'))).eqTrans (snd_pair M' x')
        have hidx := congrAp2 remF (congrMul (.eqRefl e) heu) heM
        change ZT.toZ Δe (ZT.mk (Syn.subst ![e, pairT u' (pairT M' x')] fp.pos)
          (Syn.subst ![e, pairT u' (pairT M' x')] fp.neg)) = _
        simp only [fp, subst_inst2, subst_rem, PTm.subst_mul, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hpos := congrInst2 f.pos hidx hex
        have hneg := congrInst2 f.neg hidx hex
        simp only [ZB.val, ZT.toZ, natEq hpos, natEq hneg]
      exact hL.eqTrans hR.eqSymm)
  exact zt_eq_of_ztToRat_eq ((ztToRat_sum f M x).eqSymm.eqTrans (hrat.eqTrans (ztToRat_sum fp M _)))

private theorem rationalVectorSum_entry_eq_ztToRat (F : PTm 2) (g : ZB)
    {L N x y c : PTm n}
    (hc : Γ ⊢[PRAAx] lt c L)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (inst2 F (var 0) (Syn.shift x)) (Syn.shift c) ≐ ztToRat (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] entry (rationalVectorSum F L N x) c ≐ ztToRat (g.sum N y) := by
  have hgen : ∀ (K : PTm n), Γ ⊢[PRAAx] le K N ⟶
      entry (rationalVectorSum F L K x) c ≐ ztToRat (g.sum K y) := by
    intro K
    ipra_induct K using [Fm.subst_imp, subst_le, subst_entry, subst_rationalVectorSum,
      subst_ztToRat, ZB.subst_sum]
    · refine .impI ?_
      exact (entry_congr (rational_vector_sum_zero F L x) (.eqRefl c)).eqTrans
        (((rational_zero_at L c hc).eqTrans
          (natCode_zero_eq_scalarZero.eqTrans
            (ztToRat_zero.eqSymm.eqTrans (ztToRat_congr (zt_eq_symm (zt_sum_zero g y)))))).wk)
    · ipra_step [ih] with [hc, h] using [Fm.subst_imp, subst_le, subst_entry,
        subst_rationalVectorSum, subst_ztToRat, ZB.subst_sum, Fm.subst_all, subst_lt,
        subst_inst2, ZB.subst_val]
      ipra_scope k sh Δ0 shifting [L, x, y, c]
      refine .impI ?_
      let Δ := le (succ k) (sh N) :: Δ0
      have hlt_k : Δ ⊢[PRAAx] lt k (sh N) := Prf.hyp0
      have hih' := (Prf.wk (ψ := le (succ k) (sh N)) ih).impE (le_trans (le_succ_self k) hlt_k)
      have hq := Prf.allE k (Prf.wk (ψ := le (succ k) (sh N)) h)
      simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_entry, subst_inst2, subst_ztToRat,
        ZB.subst_val, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
      have hterm := hq.impE hlt_k
      have hstep : Δ ⊢[PRAAx] entry (rationalVectorSum F L' (succ k) x') c' ≐
          add (entry (rationalVectorSum F L' k x') c') (entry (inst2 F k x') c') :=
        (entry_congr (rational_vector_sum_succ F L' k x') (.eqRefl c')).eqTrans
          (rational_add_at L' (rationalVectorSum F L' k x') (inst2 F k x') c' (Prf.wk (ψ := le (succ k) (sh N)) hc))
      exact hstep.eqTrans
        ((add_congr hih' hterm).eqTrans
          ((ztToRat_add (g.sum k y') (g.val k y')).eqTrans
            (ztToRat_congr (zt_eq_symm (zt_sum_succ g k y')))))
  exact (hgen N).impE (le_refl N)

private theorem zt_mul_add_eq {k : ℕ} {Δ : List (Fm PTm k)} (K a b : ZT k) :
    Δ ⊢[PRAAx] ZT.eq (K * a + K * b) (K * (a + b)) := by
  apply ZT.derive
  rw [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_add]
  ring

private theorem zt_subst_inst_up_shift {k : ℕ} (t : PTm (k + 1)) (z : ZT k) :
    ZT.subst (Syn.inst t) (ZT.subst (Syn.up (fun i => var i.succ)) (ZT.subst (fun i => var i.succ) z)) =
      ZT.subst (fun i => var i.succ) z := by
  cases z; simp [ZT.subst, subst_inst_up_shift]

private theorem rationalVectorSum_entry_eq_ztToRat_scaled (F : PTm 2) (g : ZB)
    (K : ZT n) {L N x y c : PTm n}
    (hc : Γ ⊢[PRAAx] lt c L)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (inst2 F (var 0) (Syn.shift x)) (Syn.shift c) ≐
        ztToRat (K.subst (fun i => var i.succ) * g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] entry (rationalVectorSum F L N x) c ≐ ztToRat (K * g.sum N y) := by
  have hgen : ∀ (M : PTm n), Γ ⊢[PRAAx] le M N ⟶
      entry (rationalVectorSum F L M x) c ≐ ztToRat (K * g.sum M y) := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_le, subst_entry, subst_rationalVectorSum,
      subst_ztToRat, ZT.subst_mul, ZB.subst_sum]
    · refine .impI ?_
      have h0 : Γ ⊢[PRAAx] ZT.eq (K * g.sum zero y) (ZT.ofNat zero) :=
        zt_eq_trans (zt_mul_congr zt_eq_refl (zt_sum_zero g y)) (zt_eq_mul_zero_right K)
      exact (entry_congr (rational_vector_sum_zero F L x) (.eqRefl c)).eqTrans
        (((rational_zero_at L c hc).eqTrans
          (natCode_zero_eq_scalarZero.eqTrans
            (ztToRat_zero.eqSymm.eqTrans (ztToRat_congr (zt_eq_symm h0))))).wk)
    · ipra_step [ih] with [hc, h] using [Fm.subst_imp, subst_le, subst_entry,
        subst_rationalVectorSum, subst_ztToRat, ZT.subst_mul, ZB.subst_sum, Fm.subst_all,
        subst_lt, subst_inst2, ZB.subst_val]
      ipra_scope k sh Δ0 shifting [L, x, y, c]
      let K' := ZT.subst (fun i => var i.succ) K
      refine .impI ?_
      let Δ := le (succ k) (sh N) :: Δ0
      have hlt_k : Δ ⊢[PRAAx] lt k (sh N) := Prf.hyp0
      have hih' := (Prf.wk (ψ := le (succ k) (sh N)) ih).impE (le_trans (le_succ_self k) hlt_k)
      have hq := Prf.allE k (Prf.wk (ψ := le (succ k) (sh N)) h)
      simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_entry, subst_inst2, subst_ztToRat,
        ZT.subst_mul, ZB.subst_val, Syn.subst_var, Syn.inst_zero, subst_inst_up_shift,
        zt_subst_inst_up_shift] at hq
      have hterm := hq.impE hlt_k
      have hstep : Δ ⊢[PRAAx] entry (rationalVectorSum F L' (succ k) x') c' ≐
          add (entry (rationalVectorSum F L' k x') c') (entry (inst2 F k x') c') :=
        (entry_congr (rational_vector_sum_succ F L' k x') (.eqRefl c')).eqTrans
          (rational_add_at L' (rationalVectorSum F L' k x') (inst2 F k x') c' (Prf.wk (ψ := le (succ k) (sh N)) hc))
      have hdist : Δ ⊢[PRAAx] ZT.eq (K' * g.sum k y' + K' * g.val k y') (K' * g.sum (succ k) y') :=
        zt_eq_trans (zt_mul_add_eq K' (g.sum k y') (g.val k y'))
          (zt_mul_congr zt_eq_refl (zt_eq_symm (zt_sum_succ g k y')))
      exact hstep.eqTrans
        ((add_congr hih' hterm).eqTrans
          ((ztToRat_add (K' * g.sum k y') (K' * g.val k y')).eqTrans
            (ztToRat_congr hdist)))
  exact (hgen N).impE (le_refl N)

private theorem rationalVectorSum_eq_of_entries (F : PTm 2) (L N x B : PTm n)
    (hB : ∃ f z, B = sequence f L z)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (rationalVectorSum F (Syn.shift L) (Syn.shift N) (Syn.shift x)) (var 0) ≐
      entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] rationalVectorSum F L N x ≐ B := by
  refine .orE (zero_or_succ N) ?_ ?_
  · have hN0 : (N ≐ zero) :: Γ ⊢[PRAAx] rationalVectorSum F L N x ≐ rationalZero L := by
      have hrw : (N ≐ zero) :: Γ ⊢[PRAAx] rationalVectorSum F L N x ≐ rationalVectorSum F L zero x := by
        ipra_congr (rationalVectorSum F (var 1) (var 0) (var 2) : PTm 3)
          with [Prf.hyp0, .eqRefl L, .eqRefl x] using [subst_rationalVectorSum]
      exact hrw.eqTrans (rational_vector_sum_zero F L x)
    refine hN0.eqTrans (packed_vectors_eq_of_entries L _ B ⟨_, _, rfl⟩ hB ?_)
    have hw : (N ≐ zero) :: Γ ⊢[PRAAx] _ := h.wk
    ipra_enter [hc] with [hw, hN0] using [subst_rationalZero]
    have hq := Prf.allE (var 0) hw
    simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_entry, subst_rationalVectorSum,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
    exact (entry_congr hN0.eqSymm (.eqRefl (var 0))).eqTrans (hq.impE hc)
  · have hNs : (N ≐ succ (pred N)) :: Γ ⊢[PRAAx]
        rationalVectorSum F L N x ≐
        rationalAdd L (rationalVectorSum F L (pred N) x) (inst2 F (pred N) x) := by
      have hrw : (N ≐ succ (pred N)) :: Γ ⊢[PRAAx]
          rationalVectorSum F L N x ≐ rationalVectorSum F L (succ (pred N)) x := by
        ipra_congr (rationalVectorSum F (var 1) (var 0) (var 2) : PTm 3)
          with [Prf.hyp0, .eqRefl L, .eqRefl x] using [subst_rationalVectorSum]
      exact hrw.eqTrans (rational_vector_sum_succ F L (pred N) x)
    refine hNs.eqTrans (packed_vectors_eq_of_entries L _ B ⟨_, _, rfl⟩ hB ?_)
    have hw : (N ≐ succ (pred N)) :: Γ ⊢[PRAAx] _ := h.wk
    ipra_enter [hc] with [hw, hNs] using [subst_rationalAdd, subst_rationalVectorSum, subst_inst2]
    have hq := Prf.allE (var 0) hw
    simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_entry, subst_rationalVectorSum,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
    exact (entry_congr hNs.eqSymm (.eqRefl (var 0))).eqTrans (hq.impE hc)

/-! ## Section 1 — Exponent-labeled minimal-polynomial orbits in `𝔽_{p^m}` -/

/-- Degree of the minimal polynomial of `g^e` in `𝔽_{p^m} = 𝔽_p[X]/(H)`. -/
def expDegree (p m H g e : PTm n) : PTm n :=
  degree p m H (power p m H g e)

/-- Lower word of the minimal polynomial of `g^e` in `𝔽_{p^m} = 𝔽_p[X]/(H)`. -/
def expLower (p m H g e : PTm n) : PTm n :=
  lower p m H (power p m H g e)

/-- Minimal-polynomial label `(deg, lower)` of `g^e` in `𝔽_{p^m} = 𝔽_p[X]/(H)`. -/
def expLabel (p m H g e : PTm n) : PTm n :=
  pairT (expDegree p m H g e) (expLower p m H g e)

ipra_subst expDegree [subst_degree, subst_power]
ipra_subst expLower [subst_lower, subst_power]
ipra_subst expLabel [subst_pairT, subst_expDegree, subst_expLower]

private theorem expDegree_eq_code (p m H g e : PTm n) :
    Γ ⊢[PRAAx] expDegree p m H g e ≐ inst2 degreeCode e (minData p m H g) :=
  (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.degree_at p m H g e).eqSymm

private theorem expLower_eq_code (p m H g e : PTm n) :
    Γ ⊢[PRAAx] expLower p m H g e ≐ inst2 lowerCode e (minData p m H g) :=
  (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.lower_at p m H g e).eqSymm

private theorem expLabel_eq_code (p m H g e : PTm n) :
    Γ ⊢[PRAAx] expLabel p m H g e ≐ inst2 label e (minData p m H g) := by
  unfold expLabel
  rw [label_at]
  exact congrPairT (expDegree_eq_code p m H g e) (expLower_eq_code p m H g e)

private theorem expLabel_rel {p m H g e : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) :
    Γ ⊢[PRAAx] relation p m H (power p m H g e) (expDegree p m H g e) (expLower p m H g e) := by
  have hr := relation_at hf g e
  have hd := expDegree_eq_code (Γ := Γ) p m H g e
  have hl := expLower_eq_code (Γ := Γ) p m H g e
  ipra_rw [hd, hl] using [subst_relation]
  exact hr

/-- For any generator `g` of `𝔽_{p^m}` and any exponent `e`, the minimal polynomial of `g^e` is
monic irreducible, not `X`, and has degree `d_e ≥ 1` dividing `m` (`d_e * (m / d_e) = m`). -/
theorem expLabel_valid {p m H g e : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g) :
    Γ ⊢[PRAAx]
      valid p (expDegree p m H g e) (expLower p m H g e) ⋏
      neg (expDegree p m H g e ≐ one ⋏ expLower p m H g e ≐ zero) ⋏
      le one (expDegree p m H g e) ⋏
      le one (quo m (expDegree p m H g e)) ⋏
      (expDegree p m H g e * quo m (expDegree p m H g e) ≐ m) := by
  have hr := expLabel_rel (g := g) (e := e) hf
  have hvf := field hr
  have hnz := unit hr (power_mem hf hg.andE₁ e).andE₂
  have hde_pos := hvf.andE₂.andE₁
  have hmul : Γ ⊢[PRAAx] expDegree p m H g e * quo m (expDegree p m H g e) ≐ m :=
    (eq_of_dvd' (pos_of_one_le hde_pos) (divides hr)).eqSymm
  have hq_pos : Γ ⊢[PRAAx] le one (quo m (expDegree p m H g e)) :=
    OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) hmul.eqSymm hf.andE₂.andE₁)
  exact .andI hvf (.andI hnz (.andI hde_pos (.andI hq_pos hmul)))

/-- At exponent `0`, `g^0 = 1` has minimal polynomial `X - 1`, i.e. `(d_0, H_0) = (1, p - 1)`. -/
theorem expLabel_at_zero {p m H g : PTm n} (hf : Γ ⊢[PRAAx] valid p m H) :
    Γ ⊢[PRAAx] expDegree p m H g zero ≐ one ⋏ expLower p m H g zero ≐ monus p one := by
  have hr := expLabel_rel (g := g) (e := zero) hf
  have hi := initial (Γ := Γ) p m H g
  ipra_rw [hi] at hr using [subst_relation]
  exact at_identity hr

/-- For any positive exponent `1 ≤ e < p^m - 1`, the minimal polynomial of `g^e` is not `X - 1`. -/
theorem expLabel_ne_linear_one_of_pos {p m H g e : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (he_pos : Γ ⊢[PRAAx] le one e) (he_lt : Γ ⊢[PRAAx] lt e (wordSize p m)) :
    Γ ⊢[PRAAx] neg (expDegree p m H g e ≐ one ⋏ expLower p m H g e ≐ monus p one) := by
  refine .impI ?_
  let φ := expDegree p m H g e ≐ one ⋏ expLower p m H g e ≐ monus p one
  let Δ := φ :: Γ
  have hz := expLabel_at_zero (Γ := Δ) (g := g) (Prf.wk (ψ := φ) hf)
  have hsame : Δ ⊢[PRAAx] inst2 label zero (minData p m H g) ≐
      inst2 label e (minData p m H g) :=
    (expLabel_eq_code p m H g zero).eqSymm.eqTrans
      ((congrPairT (hz.andE₁.eqTrans Prf.hyp0.andE₁.eqSymm)
        (hz.andE₂.eqTrans Prf.hyp0.andE₂.eqSymm)).eqTrans
        (expLabel_eq_code p m H g e))
  have hhit := label_hit (Prf.wk (ψ := φ) hf) (Prf.wk (ψ := φ) hg) (Prf.wk (ψ := φ) he_lt) hsame
  have hmiss : Δ ⊢[PRAAx] misses exponents (inst2 degreeCode zero (minData p m H g))
      (minIndices p m zero) e := by
    unfold misses
    refine .allI (.impI ?_)
    let Δk := lt (var 0) (Syn.shift (inst2 degreeCode zero (minData p m H g))) :: Δ.map Fm.shift
    have he_pos' : Δk ⊢[PRAAx] le one (Syn.shift e) := by
      simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using (Prf.wk (ψ := φ) he_pos).shift.wk
    have hM_pos : Δk ⊢[PRAAx] le one (wordSize (Syn.shift p) (Syn.shift m)) :=
      wordSize_pos (by simpa only [Fm.shift, subst_le, Syn.shift, two, PTm.subst_succ, PTm.subst_zero] using (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base (Prf.wk (ψ := φ) hf)).shift.wk)
        (by simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using (Prf.wk (ψ := φ) hf).andE₂.andE₁.shift.wk)
    have hexp0 : Δk ⊢[PRAAx]
        inst2 exponents (var 0) (Syn.shift (minIndices p m zero)) ≐ zero := by
      rw [show Syn.shift (minIndices p m zero) = minIndices (Syn.shift p) (Syn.shift m) zero by
        simp [Syn.shift, minIndices, LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.subst_indices]]
      refine (exponent_at (Γ := Δk) (Syn.shift p) (Syn.shift m) zero (var 0)).eqTrans ?_
      unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent
      exact (congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _)
    refine .impI ?_
    have h0e : ((inst2 exponents (var 0) (Syn.shift (minIndices p m zero)) ≐ Syn.shift e) :: Δk)
        ⊢[PRAAx] zero ≐ Syn.shift e := hexp0.wk.eqSymm.eqTrans Prf.hyp0
    exact Foundations.BoundedReflection.one_ne_zero _ (le_antisymm (le_congr (.eqRefl one) h0e.eqSymm he_pos'.wk) (zero_le one))
  exact hhit.impE hmiss

/-- Frobenius period of an exponent: `e · p^{d_e} ≡ e (mod p^m - 1)` for `e < p^m - 1`. -/
theorem expLabel_period {p m H g e : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (he_lt : Γ ⊢[PRAAx] lt e (wordSize p m)) :
    Γ ⊢[PRAAx] rem (e * pw p (expDegree p m H g e)) (wordSize p m) ≐ e := by
  have hr := expLabel_rel (g := g) (e := e) hf
  exact LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.read_exponent
    hf hg e (expDegree p m H g e) he_lt (period hr).eqSymm

/-- Summing a signed function over the minimal-polynomial fiber of `e₁` equals summing over its
`d_{e₁}` distinct Frobenius conjugates `h ↦ rem (e₁ * p^h) M`. -/
theorem expLabel_sum_over_fiber (f : ZB) {p m H g e₁ y : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (he₁ : Γ ⊢[PRAAx] lt e₁ (wordSize p m)) :
    let M := wordSize p m
    let d := expDegree p m H g e₁
    let fiberZB : ZB :=
      let hit := eqb (expLabel (fstT (fstT (var 1))) (sndT (fstT (var 1)))
        (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))))
        (expLabel (fstT (fstT (var 1))) (sndT (fstT (var 1)))
        (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (var 0))
      let yy := sndT (sndT (sndT (var 1)))
      ⟨hit * inst2 f.pos (var 0) yy, hit * inst2 f.neg (var 0) yy⟩
    let orbZB : ZB :=
      let idx := rem (fstT (sndT (var 1)) * pw (fstT (fstT (var 1))) (var 0)) (sndT (fstT (var 1)))
      let yy := sndT (sndT (var 1))
      ⟨inst2 f.pos idx yy, inst2 f.neg idx yy⟩
    Γ ⊢[PRAAx] ZT.eq
      (fiberZB.sum M (pairT (pairT p m) (pairT (pairT H g) (pairT e₁ y))))
      (orbZB.sum d (pairT (pairT p M) (pairT e₁ y))) := by
  intro M d fiberZB orbZB
  let _ := he₁
  have hM : Γ ⊢[PRAAx] le one M := wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  have hMp : Γ ⊢[PRAAx] M ≐ succ (pred M) := pos_of_one_le hM
  let zF := pairT (pairT p m) (pairT (pairT H g) (pairT e₁ y))
  let zO := pairT (pairT p M) (pairT e₁ y)
  let eqB : PTm 2 := eqb (rem (fstT (fstT (var 1)) * pw (sndT (fstT (var 1))) (var 0)) (fstT (sndT (var 1))))
    (sndT (sndT (var 1)))
  have heqB_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (e1' p' M' e2' h' : PTm k),
      Δ ⊢[PRAAx] inst2 eqB h' (pairT (pairT e1' p') (pairT M' e2')) ≐
        eqb (rem (e1' * pw p' h') M') e2' := by
    intro k Δ e1' p' M' e2' h'
    ipra_eval [eqB, subst_eqb_local, subst_rem, subst_pw_local]
  have hfiber_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p' m' H' g' e1' y' e2' : PTm k),
      Δ ⊢[PRAAx] ZT.eq
        (fiberZB.val e2' (pairT (pairT p' m') (pairT (pairT H' g') (pairT e1' y'))))
        (ZT.ofNat (eqb (expLabel p' m' H' g' e1') (expLabel p' m' H' g' e2')) * f.val e2' y') := by
    intro k Δ p' m' H' g' e1' y' e2'
    let zp := pairT (pairT p' m') (pairT (pairT H' g') (pairT e1' y'))
    have hp' : Δ ⊢[PRAAx] fstT (fstT zp) ≐ p' := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
    have hm' : Δ ⊢[PRAAx] sndT (fstT zp) ≐ m' := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
    have hH' : Δ ⊢[PRAAx] fstT (fstT (sndT zp)) ≐ H' :=
      (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    have hg' : Δ ⊢[PRAAx] sndT (fstT (sndT zp)) ≐ g' :=
      (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
    have he1' : Δ ⊢[PRAAx] fstT (sndT (sndT zp)) ≐ e1' :=
      (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
    have hy' : Δ ⊢[PRAAx] sndT (sndT (sndT zp)) ≐ y' :=
      (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
    have hl1 : Δ ⊢[PRAAx] expLabel (fstT (fstT zp)) (sndT (fstT zp))
        (fstT (fstT (sndT zp))) (sndT (fstT (sndT zp))) (fstT (sndT (sndT zp))) ≐
        expLabel p' m' H' g' e1' := by
      ipra_congr (expLabel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [hp', hm', hH', hg', he1'] using [subst_expLabel]
    have hl2 : Δ ⊢[PRAAx] expLabel (fstT (fstT zp)) (sndT (fstT zp))
        (fstT (fstT (sndT zp))) (sndT (fstT (sndT zp))) e2' ≐
        expLabel p' m' H' g' e2' := by
      ipra_congr (expLabel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [hp', hm', hH', hg', .eqRefl e2'] using [subst_expLabel]
    have hhit := congrEqb hl1 hl2
    apply ZT.derive
    change ZT.toZ Δ (ZT.mk (Syn.subst ![e2', zp] fiberZB.pos) (Syn.subst ![e2', zp] fiberZB.neg)) = _
    simp only [fiberZB, PTm.subst_mul, subst_eqb_local, subst_expLabel, subst_inst2,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos := congrMul hhit (congrInst2 f.pos (.eqRefl e2') hy')
    have hneg := congrMul hhit (congrInst2 f.neg (.eqRefl e2') hy')
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [ZB.val, ZT.toZ]
    rw [natEq hpos, natEq hneg]
    simp only [Q.mk_mul, map_mul]
    ring
  have horb_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p' M' e1' y' h' : PTm k),
      Δ ⊢[PRAAx] ZT.eq
        (orbZB.val h' (pairT (pairT p' M') (pairT e1' y')))
        (f.val (rem (e1' * pw p' h') M') y') := by
    intro k Δ p' M' e1' y' h'
    let zp := pairT (pairT p' M') (pairT e1' y')
    have hp' : Δ ⊢[PRAAx] fstT (fstT zp) ≐ p' := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
    have hM'' : Δ ⊢[PRAAx] sndT (fstT zp) ≐ M' := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
    have he1' : Δ ⊢[PRAAx] fstT (sndT zp) ≐ e1' := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
    have hy' : Δ ⊢[PRAAx] sndT (sndT zp) ≐ y' := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
    have hidx : Δ ⊢[PRAAx] rem (fstT (sndT zp) * pw (fstT (fstT zp)) h') (sndT (fstT zp)) ≐
        rem (e1' * pw p' h') M' :=
      congrAp2 remF (congrMul he1' (congrPw hp' (.eqRefl h'))) hM''
    apply ZT.derive
    change ZT.toZ Δ (ZT.mk (Syn.subst ![h', zp] orbZB.pos) (Syn.subst ![h', zp] orbZB.neg)) = _
    simp only [orbZB, subst_inst2, subst_rem, PTm.subst_mul, subst_pw_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos := congrInst2 f.pos hidx hy'
    have hneg := congrInst2 f.neg hidx hy'
    simp only [ZB.val, ZT.toZ, natEq hpos, natEq hneg]
  let A : ZB3 :=
    let hit := eqb (rem (fstT (fstT (var 2)) * pw (sndT (fstT (var 2))) (var 1)) (fstT (sndT (var 2)))) (var 0)
    let yy := sndT (sndT (var 2))
    ⟨hit * inst2 f.pos (var 0) yy, hit * inst2 f.neg (var 0) yy⟩
  let zA := pairT (pairT e₁ p) (pairT M y)
  have hA_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (e1' p' M' y' e2' h' : PTm k),
      Δ ⊢[PRAAx] ZT.eq (ZB3.val A e2' h' (pairT (pairT e1' p') (pairT M' y')))
        (ZT.ofNat (eqb (rem (e1' * pw p' h') M') e2') * f.val e2' y') := by
    intro k Δ e1' p' M' y' e2' h'
    let zp := pairT (pairT e1' p') (pairT M' y')
    have he1' : Δ ⊢[PRAAx] fstT (fstT zp) ≐ e1' := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
    have hp' : Δ ⊢[PRAAx] sndT (fstT zp) ≐ p' := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
    have hM'' : Δ ⊢[PRAAx] fstT (sndT zp) ≐ M' := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
    have hy' : Δ ⊢[PRAAx] sndT (sndT zp) ≐ y' := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
    have hhit := congrEqb (congrAp2 remF (congrMul he1' (congrPw hp' (.eqRefl h'))) hM'') (.eqRefl e2')
    apply ZT.derive
    change ZT.toZ Δ (ZT.mk (Syn.subst ![e2', h', zp] A.pos) (Syn.subst ![e2', h', zp] A.neg)) = _
    simp only [A, PTm.subst_mul, subst_eqb_local, subst_rem, subst_pw_local, subst_inst2,
      subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hpos := congrMul hhit (congrInst2 f.pos (.eqRefl e2') hy')
    have hneg := congrMul hhit (congrInst2 f.neg (.eqRefl e2') hy')
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [ZB.val, ZT.toZ]
    rw [natEq hpos, natEq hneg]
    simp only [Q.mk_mul, map_mul]
    ring
  have h1 : ZT.toZ Γ (fiberZB.sum M zF) = ZT.toZ Γ (A.rows.sum M (pairT d zA)) := by
    refine ZB.toZ_sum_congr fiberZB A.rows zF (pairT d zA) M ?_
    ipra_enter [he₂] with [hf, hg, he₁] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let e2 : PTm (n + 1) := var 0
    let p' := Syn.shift p; let m' := Syn.shift m; let H' := Syn.shift H; let g' := Syn.shift g
    let e1' := Syn.shift e₁; let y' := Syn.shift y; let M' := Syn.shift M; let d' := Syn.shift d
    let Δ := lt e2 M' :: Γ.map Fm.shift
    have hrow : Δ ⊢[PRAAx] ZT.eq (A.rows.val e2 (pairT d' (Syn.shift zA)))
        (ZT.ofNat (ap2 (sumF eqB) d' (pairT (pairT e1' p') (pairT M' e2))) * f.val e2 y') := by
      have hsp := ZB3.rows_val (Γ := Δ) A e2 d' (Syn.shift zA)
      let indZB : ZB := ⟨eqB, zero⟩
      have hsc : ZT.toZ Δ (A.rowBody.sum d' (pairT e2 (Syn.shift zA))) =
          ZT.toZ Δ (f.val e2 y') * ZT.toZ Δ (indZB.sum d' (pairT (pairT e1' p') (pairT M' e2))) := by
        refine ZB.toZ_sum_scale A.rowBody indZB (f.val e2 y') d' _ _ ?_
        ipra_enter [hh] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul]
        let h : PTm (n + 2) := var 0
        have hav := hA_val (Δ := lt h (Syn.shift d') :: Δ.map Fm.shift)
          (Syn.shift e1') (Syn.shift p') (Syn.shift M') (Syn.shift y') (Syn.shift e2) h
        have hrb := ZB3.rowBody_val (Γ := lt h (Syn.shift d') :: Δ.map Fm.shift) A (Syn.shift e2) h (Syn.shift (Syn.shift zA))
        have heb := heqB_at (Δ := lt h (Syn.shift d') :: Δ.map Fm.shift)
          (Syn.shift e1') (Syn.shift p') (Syn.shift M') (Syn.shift e2) h
        apply ZT.derive
        have hrb_eq := ZT.toZ_eq hrb
        have hav_eq := ZT.toZ_eq hav
        have hzA_sh : Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) zA) =
            pairT (pairT (Syn.subst (fun i => var i.succ) e1') (Syn.subst (fun i => var i.succ) p'))
              (pairT (Syn.subst (fun i => var i.succ) M') (Syn.subst (fun i => var i.succ) y')) := by
          simp [zA, e1', p', M', y', Syn.shift, subst_pairT]
        dsimp only [Syn.shift, h] at hrb_eq hav_eq heb ⊢
        rw [hzA_sh] at hrb_eq ⊢
        rw [hrb_eq, hav_eq, ZT.toZ_mul, ZT.toZ_mul]
        let Δh := lt h (Syn.shift d') :: Δ.map Fm.shift
        have hind_at : ZT.toZ Δh (indZB.val h (pairT (pairT (Syn.shift e1') (Syn.shift p')) (pairT (Syn.shift M') (Syn.shift e2)))) =
            ZT.toZ Δh (ZT.ofNat (eqb (rem (Syn.shift e1' * pw (Syn.shift p') h) (Syn.shift M')) (Syn.shift e2))) := by
          dsimp only [indZB, ZB.val, ZT.ofNat, ZT.toZ]
          rw [show inst2 (zero : PTm 2) h (pairT (pairT (Syn.shift e1') (Syn.shift p')) (pairT (Syn.shift M') (Syn.shift e2))) = zero by simp [inst2]]
          exact congrArg (· - Groth.ι (Q.mk Δh zero)) (natEq heb)
        dsimp only [Δh, Syn.shift, h] at hind_at
        rw [hind_at]
        ring
      have hind_eq_nat : ZT.toZ Δ (indZB.sum d' (pairT (pairT e1' p') (pairT M' e2))) =
          ZT.toZ Δ (ZT.ofNat (ap2 (sumF eqB) d' (pairT (pairT e1' p') (pairT M' e2)))) := by
        have hz0 : Δ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) d' (pairT (pairT e1' p') (pairT M' e2)) ≐ zero :=
          sum_zero_of_bounded (zero : PTm 2) _ d' (by ipra_enter [_hh]; ipra_eval)
        simp only [indZB, ZB.sum, ZT.toZ, ZT.ofNat, natEq hz0, Q.mk_zero, map_zero, sub_zero]
      exact ZT.derive (by
        rw [ZT.toZ_eq hsp, hsc, hind_eq_nat, ZT.toZ_mul]; ring)
    have hrel := expLabel_rel (g := g') (e := e1') hf
    have hhit_ind : Δ ⊢[PRAAx]
        eqb (expLabel p' m' H' g' e1') (expLabel p' m' H' g' e2) ≐
        ap2 (sumF eqB) d' (pairT (pairT e1' p') (pairT M' e2)) := by
      let zeq := pairT (pairT e1' p') (pairT M' e2)
      refine .orE (ex_cases eqB d' zeq) ?_ ?_
      · let Δ0 := (exB eqB d' zeq ≐ zero) :: Δ
        have hex0 : Δ0 ⊢[PRAAx] exB eqB d' zeq ≐ zero := Prf.hyp0
        have hsum0 : Δ0 ⊢[PRAAx] ap2 (sumF eqB) d' zeq ≐ zero := by
          refine sum_zero_of_bounded eqB zeq d' ?_
          ipra_enter [hh] with [hex0] using [subst_lt, subst_inst2, subst_pairT]
          exact ex_none eqB (by simpa only [exB, Foundations.BoundedReflection.nB, PTm.subst_monus, subst_one_local] using hex0) hh
        have hne_lbl : Δ0 ⊢[PRAAx] neg (expLabel p' m' H' g' e1' ≐ expLabel p' m' H' g' e2) := by
          refine .impI ?_
          let Δlbl := (expLabel p' m' H' g' e1' ≐ expLabel p' m' H' g' e2) :: Δ0
          have hsame : Δlbl ⊢[PRAAx] inst2 label e1' (minData p' m' H' g') ≐
              inst2 label e2 (minData p' m' H' g') :=
            (expLabel_eq_code p' m' H' g' e1').eqSymm.eqTrans
              (Prf.hyp0.eqTrans (expLabel_eq_code p' m' H' g' e2))
          have hMeq : M' = wordSize p' m' := subst_wordSize (fun i => var i.succ) p m
          have he2_lbl : Δlbl ⊢[PRAAx] lt e2 (wordSize p' m') := by
            have h1 : Δlbl ⊢[PRAAx] lt e2 M' :=
              Prf.wk (ψ := expLabel p' m' H' g' e1' ≐ expLabel p' m' H' g' e2)
                (Prf.wk (ψ := exB eqB d' zeq ≐ zero) he₂)
            exact lt_congr (.eqRefl e2) (by rw [hMeq]; exact .eqRefl _) h1
          have hhit := label_hit (Γ := Δlbl) hf.wk.wk hg.wk.wk he2_lbl hsame
          have hd_sh : d' = expDegree p' m' H' g' e1' := by
            simp [d', d, p', m', H', g', e1', subst_expDegree, Syn.shift]
          have hd_eq : Δlbl ⊢[PRAAx] inst2 degreeCode e1' (minData p' m' H' g') ≐ d' :=
            (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.degree_at p' m' H' g' e1').eqTrans
              (by rw [hd_sh]; exact .eqRefl _)
          have hex0_lbl : Δlbl ⊢[PRAAx] exB eqB d' zeq ≐ zero := Prf.wk hex0
          have hmiss : Δlbl ⊢[PRAAx] misses exponents d' (minIndices p' m' e1') e2 := by
            unfold misses
            ipra_enter [hh] with [hex0_lbl] using [subst_lt, subst_inst2, subst_pairT]
            have hz0 := (heqB_at (Syn.shift e1') (Syn.shift p') (Syn.shift M') (Syn.shift e2) (var 0)).eqSymm.eqTrans
              (ex_none eqB (x := pairT (pairT (Syn.shift e1') (Syn.shift p')) (pairT (Syn.shift M') (Syn.shift e2)))
                (by
                  have hzeq : Syn.shift zeq = pairT (pairT (Syn.shift e1') (Syn.shift p')) (pairT (Syn.shift M') (Syn.shift e2)) := by
                    simp [zeq, Syn.shift, subst_pairT]
                  exact hzeq ▸ (by
                    have h := hex0_lbl
                    dsimp only [exB, Foundations.BoundedReflection.nB, Foundations.BoundedReflection.allB, one] at h ⊢
                    exact h)) hh)
            refine .impI ?_
            let Δm := (inst2 exponents (var 0) (minIndices (Syn.shift p') (Syn.shift m') (Syn.shift e1')) ≐ Syn.shift e2) ::
              lt (var 0) (Syn.shift d') :: Δlbl.map Fm.shift
            have heq' : Δm ⊢[PRAAx]
                LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent (Syn.shift p') (Syn.shift m') (Syn.shift e1') (var 0) ≐ Syn.shift e2 :=
              (exponent_at (Γ := Δm) (Syn.shift p') (Syn.shift m') (Syn.shift e1') (var 0)).eqSymm.eqTrans Prf.hyp0
            have hMeq' : wordSize (Syn.shift p') (Syn.shift m') = Syn.shift M' :=
              (subst_wordSize (fun i => var i.succ) p' m').symm.trans
                (congrArg Syn.shift (subst_wordSize (fun i => var i.succ) p m).symm)
            have heq'' : Δm ⊢[PRAAx] rem (Syn.shift e1' * pw (Syn.shift p') (var 0)) (Syn.shift M') ≐ Syn.shift e2 := by
              rw [← hMeq']; exact heq'
            exact Foundations.BoundedReflection.one_ne_zero _ ((eqb_of_eq heq'').eqSymm.eqTrans (Prf.wk hz0))
          have hhit' : Δlbl ⊢[PRAAx] neg (misses exponents d' (minIndices p' m' e1') e2) := by
            ipra_rw [hd_eq] at hhit using [Foundations.FiniteImageIndicators.subst_misses]
            exact hhit
          exact hhit'.impE hmiss
        exact (eqb_of_ne hne_lbl).eqTrans hsum0.eqSymm
      · let Δ1 := (exB eqB d' zeq ≐ one) :: Δ
        let h0 := wit eqB d' zeq
        have hw := ex_elim eqB (Prf.hyp0 : Δ1 ⊢[PRAAx] exB eqB d' zeq ≐ one)
        have hh0_lt : Δ1 ⊢[PRAAx] lt h0 d' := hw.andE₁
        have hh0_one : Δ1 ⊢[PRAAx] inst2 eqB h0 zeq ≐ one :=
          .orE (eqb_cases (rem (e1' * pw p' h0) M') e2)
            (.botE _ (hw.andE₂.wk.impE ((heqB_at e1' p' M' e2 h0).eqTrans Prf.hyp0)))
            ((heqB_at e1' p' M' e2 h0).eqTrans Prf.hyp0)
        have hh0_eq : Δ1 ⊢[PRAAx] rem (e1' * pw p' h0) M' ≐ e2 :=
          eq_of_eqb ((heqB_at _ _ _ _ _).eqSymm.eqTrans hh0_one)
        have hexp_h0 : Δ1 ⊢[PRAAx] inst2 exponents h0 (minIndices p' m' e1') ≐ e2 :=
          (exponent_at p' m' e1' h0).eqTrans (by
            unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent
            simpa only [M', M, p', m', subst_wordSize, Syn.shift] using hh0_eq)
        have hsame_lbl : Δ1 ⊢[PRAAx] expLabel p' m' H' g' e1' ≐ expLabel p' m' H' g' e2 :=
          (expLabel_eq_code p' m' H' g' e1').eqTrans
            ((label_on_orbit hf.wk hg.andE₁.wk hexp_h0).eqTrans
              (expLabel_eq_code p' m' H' g' e2).eqSymm)
        have hsum1 : Δ1 ⊢[PRAAx] ap2 (sumF eqB) d' zeq ≐ one := by
          refine sum_eq_one_of_unique_hit hh0_lt
            ((heqB_at _ _ _ _ _).eqTrans (eqb_of_eq hh0_eq)) ?_
          have hrel1 := Prf.wk (ψ := exB eqB d' zeq ≐ one) hrel
          have hg1 := Prf.wk (ψ := exB eqB d' zeq ≐ one) hg.andE₁
          ipra_enter [hh] with [hrel1, hg1, hh0_lt, hh0_eq] using [subst_lt, subst_inst2, subst_pairT, subst_relation, subst_power, subst_expDegree, subst_expLower]
          refine .impI ?_
          let Δneg := neg (var 0 ≐ Syn.shift h0) :: lt (var 0) (Syn.shift d') :: Δ1.map Fm.shift
          have hne_h : Δneg ⊢[PRAAx] neg (var 0 ≐ Syn.shift h0) := Prf.hyp0
          have hzeq_s : Syn.subst (fun i => var i.succ) zeq =
              pairT (pairT (Syn.shift e1') (Syn.shift p')) (pairT (Syn.shift M') (Syn.shift e2)) := by
            simp [zeq, subst_pairT, Syn.shift]
          refine .orE (eqb_cases (rem (Syn.shift e1' * pw (Syn.shift p') (var 0)) (Syn.shift M')) (Syn.shift e2))
            (by rw [hzeq_s]; exact (heqB_at (Syn.shift e1') (Syn.shift p') (Syn.shift M') (Syn.shift e2) (var 0)).eqTrans Prf.hyp0) ?_
          let Δeq := (eqb (rem (Syn.shift e1' * pw (Syn.shift p') (var 0)) (Syn.shift M')) (Syn.shift e2) ≐ one) :: Δneg
          have hhit_h : Δeq ⊢[PRAAx] rem (Syn.shift e1' * pw (Syn.shift p') (var 0)) (Syn.shift M') ≐ Syn.shift e2 :=
            eq_of_eqb Prf.hyp0
          have hMeq_s : wordSize (Syn.shift p') (Syn.shift m') = Syn.shift M' :=
            (subst_wordSize (fun i => var i.succ) p' m').symm.trans
              (congrArg Syn.shift (subst_wordSize (fun i => var i.succ) p m).symm)
          have hhit_h' : Δeq ⊢[PRAAx]
              LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent (Syn.shift p') (Syn.shift m') (Syn.shift e1') (var 0) ≐ Syn.shift e2 := by
            unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent
            change Δeq ⊢[PRAAx] rem (Syn.shift e1' * pw (Syn.shift p') (var 0)) (wordSize (Syn.shift p') (Syn.shift m')) ≐ Syn.shift e2
            rw [hMeq_s]; exact hhit_h
          have hh0_eq' : Δeq ⊢[PRAAx]
              LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent (Syn.shift p') (Syn.shift m') (Syn.shift e1') (Syn.shift h0) ≐ Syn.shift e2 := by
            unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.exponent
            change Δeq ⊢[PRAAx] rem (Syn.shift e1' * pw (Syn.shift p') (Syn.shift h0)) (wordSize (Syn.shift p') (Syn.shift m')) ≐ Syn.shift e2
            rw [hMeq_s]; exact Prf.wk (Prf.wk hh0_eq)
          have hsame_exp : Δeq ⊢[PRAAx]
              inst2 exponents (var 0) (minIndices (Syn.shift p') (Syn.shift m') (Syn.shift e1')) ≐
              inst2 exponents (Syn.shift h0) (minIndices (Syn.shift p') (Syn.shift m') (Syn.shift e1')) :=
            (exponent_at (Γ := Δeq) _ _ _ _).eqTrans (hhit_h'.eqTrans (hh0_eq'.eqSymm.eqTrans (exponent_at (Γ := Δeq) _ _ _ _).eqSymm))
          have hd_eq : Syn.subst (fun i => var i.succ) d' =
              expDegree (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p))
                (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) m))
                (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) H))
                (Syn.subst (fun i => var i.succ) g')
                (Syn.subst (fun i => var i.succ) e1') :=
            (congrArg Syn.shift (subst_expDegree (fun i => var i.succ) p m H g e₁)).trans
              (subst_expDegree (fun i => var i.succ) p' m' H' g' e1')
          have hsep_eq := LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal.separate_exponents
            (Γ := Δeq) (Prf.wk (Prf.wk hg1)) (Prf.wk (Prf.wk hrel1))
            (lt_congr (.eqRefl _) (by rw [← hd_eq]; exact .eqRefl _) (Prf.wk (Prf.wk hh)))
            (lt_congr (.eqRefl _) (by rw [← hd_eq]; exact .eqRefl _) (Prf.wk (Prf.wk hh0_lt)))
            hsame_exp
          exact .botE _ ((Prf.wk hne_h).impE hsep_eq)
        exact (eqb_of_eq hsame_lbl).eqTrans hsum1.eqSymm
    have hfv := hfiber_val (Δ := Δ) p' m' H' g' e1' y' e2
    have hzF_sh : Syn.subst (fun i => var i.succ) zF = pairT (pairT p' m') (pairT (pairT H' g') (pairT e1' y')) := by
      simp [zF, p', m', H', g', e1', y', Syn.shift, subst_pairT]
    rw [← hzF_sh] at hfv
    exact zt_eq_trans hfv (zt_eq_trans (zt_mul_congr (zt_ofNat_congr hhit_ind) zt_eq_refl) (zt_eq_symm hrow))
  have h2 := ZB3.toZ_fubini (Γ := Γ) A M d zA
  have h3 : ZT.toZ Γ (A.cols.sum d (pairT M zA)) = ZT.toZ Γ (orbZB.sum d zO) := by
    refine ZB.toZ_sum_congr A.cols orbZB (pairT M zA) zO d ?_
    ipra_enter [hh] with [hf, hg, he₁, hMp] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let h : PTm (n + 1) := var 0
    let p' := Syn.shift p; let M' := Syn.shift M; let e1' := Syn.shift e₁; let y' := Syn.shift y
    let Δ := lt h (Syn.shift d) :: Γ.map Fm.shift
    let orb_h := rem (e1' * pw p' h) M'
    have horb_lt : Δ ⊢[PRAAx] lt orb_h M' := rem_lt_local hMp
    have hcol_eq : Δ ⊢[PRAAx] ZT.eq (A.cols.val h (pairT M' (Syn.shift zA)))
        (A.colBody.sum M' (pairT h (Syn.shift zA))) :=
      ZB3.cols_val A h M' (Syn.shift zA)
    have hsingle : Δ ⊢[PRAAx] ZT.eq (A.colBody.sum M' (pairT h (Syn.shift zA)))
        (A.colBody.val orb_h (pairT h (Syn.shift zA))) := by
      refine zt_sum_eq_single horb_lt ?_
      ipra_enter [he₂] with [hMp] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, subst_pairT]
      refine .impI ?_
      let Δhe := neg (var 0 ≐ Syn.shift orb_h) :: lt (var 0) (Syn.shift M') :: Δ.map Fm.shift
      have hne : Δhe ⊢[PRAAx] neg (var 0 ≐ Syn.shift orb_h) := Prf.hyp0
      have hcv := ZB3.colBody_val (Γ := Δhe) A (var 0) (Syn.shift h) (Syn.shift (Syn.shift zA))
      have hav := hA_val (Δ := Δhe) (Syn.shift e1') (Syn.shift p') (Syn.shift M') (Syn.shift y') (var 0) (Syn.shift h)
      have hne_sym : Δhe ⊢[PRAAx] neg (Syn.shift orb_h ≐ var 0) :=
        .impI ((Prf.wk hne).impE Prf.hyp0.eqSymm)
      have hzero : Δhe ⊢[PRAAx] ZT.eq
          (ZT.ofNat (eqb (Syn.shift orb_h) (var 0)) * f.val (var 0) (Syn.shift y'))
          (ZT.ofNat zero) :=
        zt_eq_trans (zt_mul_congr (zt_ofNat_congr (eqb_of_ne hne_sym)) zt_eq_refl)
          (ZT.derive (by rw [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring))
      have hzA_sh : Syn.shift (Syn.shift zA) =
          pairT (pairT (Syn.shift e1') (Syn.shift p')) (pairT (Syn.shift M') (Syn.shift y')) := by
        simp [zA, e1', p', M', y', Syn.shift, subst_pairT]
      rw [← hzA_sh] at hav
      exact zt_eq_trans hcv (zt_eq_trans hav (by
        have horb_s : Syn.shift orb_h = rem (Syn.shift e1' * pw (Syn.shift p') (Syn.shift h)) (Syn.shift M') := by
          simp [orb_h, Syn.shift, PTm.subst_mul]
        exact zt_eq_trans (zt_mul_congr (zt_ofNat_congr (congrEqb (by rw [horb_s]; exact .eqRefl _) (.eqRefl _))) zt_eq_refl) hzero))
    have hhit_val : Δ ⊢[PRAAx] ZT.eq (A.colBody.val orb_h (pairT h (Syn.shift zA)))
        (f.val orb_h y') := by
      have hcv := ZB3.colBody_val (Γ := Δ) A orb_h h (Syn.shift zA)
      have hav := hA_val (Δ := Δ) e1' p' M' y' orb_h h
      have hone : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (eqb orb_h orb_h) * f.val orb_h y') (f.val orb_h y') :=
        zt_eq_trans (zt_mul_congr (zt_ofNat_congr (eqb_of_eq (.eqRefl orb_h))) zt_eq_refl)
          (ZT.derive (by rw [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one]; ring))
      have hzA_sh : Syn.shift zA = pairT (pairT e1' p') (pairT M' y') := by
        simp [zA, e1', p', M', y', Syn.shift, subst_pairT]
      rw [← hzA_sh] at hav
      exact zt_eq_trans hcv (zt_eq_trans hav hone)
    have hzO_sh : Syn.shift zO = pairT (pairT p' M') (pairT e1' y') := by
      simp [zO, p', M', e1', y', Syn.shift, subst_pairT]
    have hov := horb_val (Δ := Δ) p' M' e1' y' h
    rw [← hzO_sh] at hov
    exact zt_eq_trans hcol_eq (zt_eq_trans hsingle (zt_eq_trans hhit_val (zt_eq_symm hov)))
  exact ZT.derive (h1.trans (h2.trans h3))

/-- Periodicity of signed orbit sums: if `e₁ · p^d ≡ e₁ (mod M)` with `M ≥ 1`, then summing over
`d * q` shifts equals `q` times the sum over `d` shifts. -/
theorem periodic_orbit_sum_mul (f : ZB) {M p e₁ d q y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hper : Γ ⊢[PRAAx] rem (e₁ * pw p d) M ≐ e₁) :
    let orbZB : ZB :=
      let idx := rem (fstT (sndT (var 1)) * pw (fstT (fstT (var 1))) (var 0)) (sndT (fstT (var 1)))
      let yy := sndT (sndT (var 1))
      ⟨inst2 f.pos idx yy, inst2 f.neg idx yy⟩
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat q * orbZB.sum d (pairT (pairT p M) (pairT e₁ y)))
      (orbZB.sum (d * q) (pairT (pairT p M) (pairT e₁ y))) := by
  intro orbZB
  have hMp := pos_of_one_le hM
  have horb_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p' M' e1' y' h' : PTm k),
      Δ ⊢[PRAAx] ZT.eq
        (orbZB.val h' (pairT (pairT p' M') (pairT e1' y')))
        (f.val (rem (e1' * pw p' h') M') y') := by
    intro k Δ p' M' e1' y' h'
    let zp := pairT (pairT p' M') (pairT e1' y')
    have hp' : Δ ⊢[PRAAx] fstT (fstT zp) ≐ p' := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
    have hM'' : Δ ⊢[PRAAx] sndT (fstT zp) ≐ M' := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
    have he1' : Δ ⊢[PRAAx] fstT (sndT zp) ≐ e1' := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
    have hy' : Δ ⊢[PRAAx] sndT (sndT zp) ≐ y' := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
    have hidx : Δ ⊢[PRAAx] rem (fstT (sndT zp) * pw (fstT (fstT zp)) h') (sndT (fstT zp)) ≐
        rem (e1' * pw p' h') M' :=
      congrAp2 remF (congrMul he1' (congrPw hp' (.eqRefl h'))) hM''
    apply ZT.derive
    change ZT.toZ Δ (ZT.mk (Syn.subst ![h', zp] orbZB.pos) (Syn.subst ![h', zp] orbZB.neg)) = _
    simp only [orbZB, subst_inst2, subst_rem, PTm.subst_mul, subst_pw_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos := congrInst2 f.pos hidx hy'
    have hneg := congrInst2 f.neg hidx hy'
    simp only [ZB.val, ZT.toZ, natEq hpos, natEq hneg]
  have hper_mul : ∀ {r : ℕ} {Δr : List (Fm PTm r)} {Mr pr e1r dr : PTm r}
      (_ : Δr ⊢[PRAAx] Mr ≐ succ (pred Mr)) (_ : Δr ⊢[PRAAx] rem (e1r * pw pr dr) Mr ≐ e1r) (kr : PTm r),
      Δr ⊢[PRAAx] rem (e1r * pw pr (dr * kr)) Mr ≐ rem e1r Mr := by
    intro r Δr Mr pr e1r dr hMr hpr kr
    ipra_induct kr using [subst_rem, subst_pw_local, PTm.subst_mul]
    · exact congrAp2 remF
        ((congrMul (.eqRefl e1r) ((congrPw (.eqRefl pr) (mul_zero dr)).eqTrans (pw_zero pr))).eqTrans (mul_one_right e1r))
        (.eqRefl Mr)
    · ipra_step [ih] with [hMr, hpr] using [subst_rem, subst_pw_local, PTm.subst_mul]
      ipra_scope k sh Δ shifting [Mr]
      let p' := sh pr; let e1' := sh e1r; let d' := sh dr
      have hsp : Δ ⊢[PRAAx] e1' * pw p' (d' * succ k) ≐ (e1' * pw p' d') * pw p' (d' * k) :=
        (congrMul (.eqRefl e1') ((congrPw (.eqRefl p') (mul_succ d' k)).eqTrans
          ((pw_add p' (d' * k) d').eqTrans (mul_comm _ _)))).eqTrans (by ipra_ring)
      have hper' : Δ ⊢[PRAAx] rem (e1' * pw p' d') Mr' ≐ rem e1' Mr' :=
        (rem_idem (x := e1' * pw p' d') hMr).eqSymm.eqTrans (congrAp2 remF hpr (.eqRefl Mr'))
      have hm1 := Foundations.ChineseRemainder.rem_mul_congr_both hMr
        (x := e1' * pw p' d') (y := e1') (x' := pw p' (d' * k)) (y' := pw p' (d' * k))
        hper' (.eqRefl _)
      exact (congrAp2 remF hsp (.eqRefl Mr')).eqTrans (hm1.eqTrans ih)
  ipra_induct q using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_sum, PTm.subst_mul]
  · have h0 : Γ ⊢[PRAAx] d * zero ≐ zero := mul_zero d
    have hEq : Γ ⊢[PRAAx] ZT.eq (orbZB.sum (d * zero) (pairT (pairT p M) (pairT e₁ y)))
        (orbZB.sum zero (pairT (pairT p M) (pairT e₁ y))) := by
      ipra_rw [h0] using [ZT.subst_eq, ZB.subst_sum]
      exact zt_eq_refl
    exact zt_eq_trans (ZT.derive (by rw [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring))
      (zt_eq_symm (zt_eq_trans hEq (zt_sum_zero orbZB _)))
  · ipra_step [ih] with [hMp, hper] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_sum, PTm.subst_mul]
    ipra_scope k sh Δ shifting [M]
    let p' := sh p; let e1' := sh e₁; let d' := sh d; let y' := sh y
    let z := pairT (pairT p' M') (pairT e1' y')
    have hsp : Δ ⊢[PRAAx] d' * succ k ≐ d' * k + d' := mul_succ d' k
    have hpos_sp := sum_split (Γ := Δ) orbZB.pos (d' * k) d' z
    have hneg_sp := sum_split (Γ := Δ) orbZB.neg (d' * k) d' z
    have hshift : Δ ⊢[PRAAx] ZT.eq
        ((ZB.mk (offB orbZB.pos) (offB orbZB.neg)).sum d' (pairT (d' * k) z))
        (orbZB.sum d' z) := by
      refine zt_sum_congr_bounded _ orbZB d' (pairT (d' * k) z) z ?_
      ipra_enter [hh] with [hMp, hper] using [ZT.subst_eq, ZB.subst_val]
      let h : PTm (n + 2) := var 0
      let Δh := lt (var 0) (Syn.subst (fun i => var i.succ) d') :: List.map Fm.shift Δ
      have hoff_at : Δh ⊢[PRAAx] ZT.eq
          ((ZB.mk (offB orbZB.pos) (offB orbZB.neg)).val h (pairT (Syn.shift (d' * k)) (Syn.shift z)))
          (orbZB.val (Syn.shift (d' * k) + h) (Syn.shift z)) := by
        apply ZT.derive
        simp only [offB, ZB.val, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
          PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hp1 := congrInst2 (Γ := Δh) orbZB.pos
          (congrAdd (fst_pair (Syn.shift (d' * k)) (Syn.shift z)) (.eqRefl h))
          (snd_pair (Syn.shift (d' * k)) (Syn.shift z))
        have hn1 := congrInst2 (Γ := Δh) orbZB.neg
          (congrAdd (fst_pair (Syn.shift (d' * k)) (Syn.shift z)) (.eqRefl h))
          (snd_pair (Syn.shift (d' * k)) (Syn.shift z))
        change ZT.toZ Δh (ZT.mk (inst2 orbZB.pos (fstT (pairT (Syn.shift (d' * k)) (Syn.shift z)) + h) (sndT (pairT (Syn.shift (d' * k)) (Syn.shift z))))
          (inst2 orbZB.neg (fstT (pairT (Syn.shift (d' * k)) (Syn.shift z)) + h) (sndT (pairT (Syn.shift (d' * k)) (Syn.shift z))))) =
          ZT.toZ Δh (ZT.mk (inst2 orbZB.pos (Syn.shift (d' * k) + h) (Syn.shift z)) (inst2 orbZB.neg (Syn.shift (d' * k) + h) (Syn.shift z)))
        simp only [ZT.toZ, natEq hp1, natEq hn1]
      have harg : Δh ⊢[PRAAx]
          rem (Syn.shift e1' * pw (Syn.shift p') (Syn.shift (d' * k) + h)) (Syn.shift M') ≐
          rem (Syn.shift e1' * pw (Syn.shift p') h) (Syn.shift M') := by
        have hp_add : Δh ⊢[PRAAx]
            Syn.shift e1' * pw (Syn.shift p') (Syn.shift (d' * k) + h) ≐
            (Syn.shift e1' * pw (Syn.shift p') (Syn.shift (d' * k))) * pw (Syn.shift p') h :=
          (congrMul (.eqRefl _) (pw_add _ _ _)).eqTrans (by ipra_ring)
        have hMp_h : Δh ⊢[PRAAx] Syn.shift M' ≐ succ (pred (Syn.shift M')) := hMp
        have hper_h : Δh ⊢[PRAAx] rem (Syn.shift e1' * pw (Syn.shift p') (Syn.shift d')) (Syn.shift M') ≐ Syn.shift e1' := hper
        have hpm' := hper_mul hMp_h hper_h (Syn.shift k)
        have hpm'' : Δh ⊢[PRAAx]
            rem (Syn.shift e1' * pw (Syn.shift p') (Syn.shift (d' * k))) (Syn.shift M') ≐
            rem (Syn.shift e1') (Syn.shift M') := by
          simpa only [Syn.shift, PTm.subst_mul] using hpm'
        exact (congrAp2 remF hp_add (.eqRefl _)).eqTrans
          (Foundations.ChineseRemainder.rem_mul_congr_both hMp_h hpm'' (.eqRefl _))
      have hz_sh : Syn.shift z = pairT (pairT (Syn.shift p') (Syn.shift M')) (pairT (Syn.shift e1') (Syn.shift y')) := by
        simp [z, Syn.shift, subst_pairT]
      have hv1 := horb_val (Δ := Δh) (Syn.shift p') (Syn.shift M') (Syn.shift e1') (Syn.shift y') (Syn.shift (d' * k) + h)
      have hv2 := horb_val (Δ := Δh) (Syn.shift p') (Syn.shift M') (Syn.shift e1') (Syn.shift y') h
      rw [← hz_sh] at hv1 hv2
      have hfeq : Δh ⊢[PRAAx] ZT.eq
          (f.val (rem (Syn.shift e1' * pw (Syn.shift p') (Syn.shift (d' * k) + h)) (Syn.shift M')) (Syn.shift y'))
          (f.val (rem (Syn.shift e1' * pw (Syn.shift p') h) (Syn.shift M')) (Syn.shift y')) := by
        ipra_rw [harg] using [ZT.subst_eq, ZB.subst_val]
        exact zt_eq_refl
      have hoff_at' : (lt (var 0) (Syn.subst (fun i => var i.succ) d') :: List.map Fm.shift Δ) ⊢[PRAAx] ZT.eq
          ((ZB.mk (offB orbZB.pos) (offB orbZB.neg)).val (var 0)
            (pairT (Syn.subst (fun i => var i.succ) d' * Syn.subst (fun i => var i.succ) k) (Syn.subst (fun i => var i.succ) z)))
          (orbZB.val (Syn.shift (d' * k) + h) (Syn.shift z)) := by
        simpa only [Δh, h, Syn.shift, PTm.subst_mul] using hoff_at
      exact zt_eq_trans hoff_at' (zt_eq_trans hv1 (zt_eq_trans hfeq (zt_eq_symm hv2)))
    have hsplit : Δ ⊢[PRAAx] ZT.eq (orbZB.sum (d' * succ k) z)
        (orbZB.sum (d' * k) z + orbZB.sum d' z) := by
      have hstep1 : Δ ⊢[PRAAx] ZT.eq (orbZB.sum (d' * succ k) z)
          (orbZB.sum (d' * k) z + (ZB.mk (offB orbZB.pos) (offB orbZB.neg)).sum d' (pairT (d' * k) z)) :=
        ZT.derive (by
          have hp_eq := natEq ((congrAp2 (sumF orbZB.pos) hsp (.eqRefl z)).eqTrans hpos_sp)
          have hn_eq := natEq ((congrAp2 (sumF orbZB.neg) hsp (.eqRefl z)).eqTrans hneg_sp)
          rw [ZT.toZ_add]
          simp only [ZB.sum, ZT.toZ, hp_eq, hn_eq, Q.mk_add, map_add]
          ring)
      exact zt_eq_trans hstep1 (zt_eq_add_congr zt_eq_refl hshift)
    refine zt_eq_symm (zt_eq_trans hsplit (zt_eq_trans (zt_eq_add_congr (zt_eq_symm ih) zt_eq_refl) ?_))
    exact ZT.derive (by
      rw [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat,
        natEq (succ_eq_add_one k), Q.mk_add, Q.mk_one, map_add, map_one]
      have hsub : ZT.subst (fun i => var i.succ) (orbZB.sum d (pairT (pairT p M) (pairT e₁ y))) =
          orbZB.sum (subst (fun i => var i.succ) d)
            (pairT (pairT (subst (fun i => var i.succ) p) (subst (fun i => var i.succ) M))
              (pairT (subst (fun i => var i.succ) e₁) (subst (fun i => var i.succ) y))) := by
        simp [ZB.subst_sum, subst_pairT]
      change Groth.ι (Q.mk _ k) * ZT.toZ _ (ZT.subst (fun i => var i.succ) (orbZB.sum d (pairT (pairT p M) (pairT e₁ y)))) +
        ZT.toZ _ (orbZB.sum (subst (fun i => var i.succ) d) (pairT (pairT (subst (fun i => var i.succ) p) (subst (fun i => var i.succ) M)) (pairT (subst (fun i => var i.succ) e₁) (subst (fun i => var i.succ) y)))) =
        (Groth.ι (Q.mk _ k) + 1) * ZT.toZ _ (ZT.subst (fun i => var i.succ) (orbZB.sum d (pairT (pairT p M) (pairT e₁ y))))
      rw [hsub]
      ring)

/-! ## Section 2 — Concrete cyclic-vector-valued `tauVec` on `GL_m(𝔽_p)` -/

/-- Packed parameter tuple for `tauCoordTermZB`. -/
def tauCoordData (p m H g b A c : PTm n) : PTm n :=
  pairT (pairT p m) (pairT (pairT H g) (pairT b (pairT A c)))

ipra_subst tauCoordData [subst_pairT]

/-- Signed term `e ↦ [b · e ≡ c (mod p^m - 1)] · primaryValue p m d_e H_e A`. -/
def tauCoordTermZB : ZB :=
  let pm := fstT (var 1)
  let p := fstT pm
  let m := sndT pm
  let r := sndT (var 1)
  let Hg := fstT r
  let H := fstT Hg
  let g := sndT Hg
  let bAc := sndT r
  let b := fstT bAc
  let A := fstT (sndT bAc)
  let c := sndT (sndT bAc)
  let d_e := expDegree p m H g (var 0)
  let H_e := expLower p m H g (var 0)
  let hit := eqb (rem (b * var 0) (wordSize p m)) c
  let v := primaryValue p m d_e H_e A
  ⟨hit * v.pos, hit * v.neg⟩

theorem tauCoordTermZB_val (p m H g b A c e : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tauCoordTermZB.val e (tauCoordData p m H g b A c))
      (ZT.ofNat (eqb (rem (b * e) (wordSize p m)) c) *
        primaryValue p m (expDegree p m H g e) (expLower p m H g e) A) := by
  let z := tauCoordData p m H g b A c
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hm : Γ ⊢[PRAAx] sndT (fstT z) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hH : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ H :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Γ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ g :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ b :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hA : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT z))) ≐ A :=
    (congrFst (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
      ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hc : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT z))) ≐ c :=
    (congrSnd (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
      ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have hd : Γ ⊢[PRAAx] expDegree (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z)))
      (sndT (fstT (sndT z))) e ≐ expDegree p m H g e := by
    ipra_congr (expDegree (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hp, hm, hH, hg, .eqRefl e] using [subst_expDegree]
  have hl : Γ ⊢[PRAAx] expLower (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z)))
      (sndT (fstT (sndT z))) e ≐ expLower p m H g e := by
    ipra_congr (expLower (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hp, hm, hH, hg, .eqRefl e] using [subst_expLower]
  have hsize : Γ ⊢[PRAAx] wordSize (fstT (fstT z)) (sndT (fstT z)) ≐ wordSize p m := by
    ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp, hm] using [subst_wordSize]
  have hhit : Γ ⊢[PRAAx] eqb (rem (fstT (sndT (sndT z)) * e) (wordSize (fstT (fstT z)) (sndT (fstT z))))
      (sndT (sndT (sndT (sndT z)))) ≐ eqb (rem (b * e) (wordSize p m)) c :=
    congrEqb (congrAp2 remF (congrMul hb (.eqRefl e)) hsize) hc
  have hp1 : Γ ⊢[PRAAx]
      (primaryValue (fstT (fstT z)) (sndT (fstT z))
        (expDegree (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (expLower (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (fstT (sndT (sndT (sndT z))))).pos ≐
      (primaryValue p m (expDegree p m H g e) (expLower p m H g e) A).pos := by
    ipra_congr ((primaryValue (var 0) (var 1) (var 2) (var 3) (var 4)).pos : PTm 5)
      with [hp, hm, hd, hl, hA] using [subst_primaryValue]
  have hn1 : Γ ⊢[PRAAx]
      (primaryValue (fstT (fstT z)) (sndT (fstT z))
        (expDegree (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (expLower (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (fstT (sndT (sndT (sndT z))))).neg ≐
      (primaryValue p m (expDegree p m H g e) (expLower p m H g e) A).neg := by
    ipra_congr ((primaryValue (var 0) (var 1) (var 2) (var 3) (var 4)).neg : PTm 5)
      with [hp, hm, hd, hl, hA] using [subst_primaryValue]
  have hp_sub : Syn.subst ![e, z]
      (primaryValue (fstT (fstT (var 1))) (sndT (fstT (var 1)))
        (expDegree (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (expLower (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (fstT (sndT (sndT (sndT (var 1)))))).pos =
      (primaryValue (fstT (fstT z)) (sndT (fstT z))
        (expDegree (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (expLower (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (fstT (sndT (sndT (sndT z))))).pos := by
    exact (congrArg ZT.pos (subst_primaryValue ![e, z]
        (fstT (fstT (var 1))) (sndT (fstT (var 1)))
        (expDegree (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (expLower (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (fstT (sndT (sndT (sndT (var 1))))))).trans (by simp [subst_fstT, subst_sndT, subst_expDegree, subst_expLower, Syn.subst_var])
  have hn_sub : Syn.subst ![e, z]
      (primaryValue (fstT (fstT (var 1))) (sndT (fstT (var 1)))
        (expDegree (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (expLower (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (fstT (sndT (sndT (sndT (var 1)))))).neg =
      (primaryValue (fstT (fstT z)) (sndT (fstT z))
        (expDegree (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (expLower (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z))) (sndT (fstT (sndT z))) e)
        (fstT (sndT (sndT (sndT z))))).neg := by
    exact (congrArg ZT.neg (subst_primaryValue ![e, z]
        (fstT (fstT (var 1))) (sndT (fstT (var 1)))
        (expDegree (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (expLower (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (var 0))
        (fstT (sndT (sndT (sndT (var 1))))))).trans (by simp [subst_fstT, subst_sndT, subst_expDegree, subst_expLower, Syn.subst_var])
  apply ZT.derive
  change ZT.toZ Γ (ZT.mk (Syn.subst ![e, z] tauCoordTermZB.pos) (Syn.subst ![e, z] tauCoordTermZB.neg)) = _
  rw [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ, tauCoordTermZB, PTm.subst_mul, subst_eqb_local, subst_rem, subst_wordSize,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hp_sub, hn_sub, natEq (congrMul hhit hp1), natEq (congrMul hhit hn1)]
  simp only [Q.mk_mul, map_mul]
  ring

/-- Signed coordinate `c` of the single-block cuspidal/Green vector `τ_b(A)`:
`(-1)^{m-1} ∑_{e < p^m - 1} [b · e ≡ c (mod p^m - 1)] · A_{P_e}(A)`. -/
def tauSignedCoord (p m H g b A c : PTm n) : ZT n :=
  sign (pred m) * tauCoordTermZB.sum (wordSize p m) (tauCoordData p m H g b A c)

theorem subst_tauSignedCoord {k r : ℕ} (σ : Fin k → PTm r) (p m H g b A c : PTm k) :
    ZT.subst σ (tauSignedCoord p m H g b A c) =
      tauSignedCoord (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ H) (Syn.subst σ g)
        (Syn.subst σ b) (Syn.subst σ A) (Syn.subst σ c) := by
  simp [tauSignedCoord, ZT.subst_mul, subst_sign, ZB.subst_sum, subst_tauCoordData]

private def tauVecSeqBody : PTm 2 :=
  let pm := fstT (var 1)
  let p := fstT pm
  let m := sndT pm
  let r := sndT (var 1)
  let Hg := fstT r
  let H := fstT Hg
  let g := sndT Hg
  let bA := sndT r
  let b := fstT bA
  let A := sndT bA
  ztToRat (tauSignedCoord p m H g b A (var 0))

/-- Concrete cyclic-vector-valued `tauVec` on `GL_m(𝔽_p)` of period `M = p^m - 1`. -/
def tauVec (p m H g b A : PTm n) : PTm n :=
  sequence tauVecSeqBody (wordSize p m) (pairT (pairT p m) (pairT (pairT H g) (pairT b A)))

theorem subst_tauVec {k r : ℕ} (σ : Fin k → PTm r) (p m H g b A : PTm k) :
    Syn.subst σ (tauVec p m H g b A) =
      tauVec (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ H) (Syn.subst σ g)
        (Syn.subst σ b) (Syn.subst σ A) := by
  simp [tauVec, subst_sequence, subst_pairT]

/-- Coordinate readback of `tauVec` for `c < p^m - 1`. -/
theorem tauVec_at (p m H g b A c : PTm n) (hc : Γ ⊢[PRAAx] lt c (wordSize p m)) :
    Γ ⊢[PRAAx] entry (tauVec p m H g b A) c ≐ ztToRat (tauSignedCoord p m H g b A c) := by
  refine (sequence_decode tauVecSeqBody hc).eqTrans ?_
  let z := pairT (pairT p m) (pairT (pairT H g) (pairT b A))
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hm : Γ ⊢[PRAAx] sndT (fstT z) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hH : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ H :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Γ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ g :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ b :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hA : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ A :=
    (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  change Γ ⊢[PRAAx] Syn.subst ![c, z] tauVecSeqBody ≐ _
  simp only [tauVecSeqBody, subst_ztToRat, subst_tauSignedCoord, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (ztToRat (tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) : PTm 7)
    with [hp, hm, hH, hg, hb, hA, .eqRefl c] using [subst_ztToRat, subst_tauSignedCoord]

/-- Each coordinate `c < p^m - 1` of `tauVec` represents `tauSignedCoord` with denominator `1`. -/
theorem tauVec_represents (p m H g b A c : PTm n) (hc : Γ ⊢[PRAAx] lt c (wordSize p m)) :
    Γ ⊢[PRAAx] represents (entry (tauVec p m H g b A) c) (tauSignedCoord p m H g b A c) one := by
  have h1 := (tauVec_at p m H g b A c hc).eqTrans (normalize_one (tauSignedCoord p m H g b A c)).eqSymm
  ipra_rw [h1] using [RationalArithmetic.subst_represents]
  exact normalize_preserves_value (tauSignedCoord p m H g b A c) one (le_refl one)

private theorem tauVec_eq_of_signed_eq {p m H g b₁ b₂ A₁ A₂ : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (wordSize p m)) ⟶
      ZT.eq (tauSignedCoord (Syn.shift p) (Syn.shift m) (Syn.shift H) (Syn.shift g)
        (Syn.shift b₁) (Syn.shift A₁) (var 0))
        (tauSignedCoord (Syn.shift p) (Syn.shift m) (Syn.shift H) (Syn.shift g)
          (Syn.shift b₂) (Syn.shift A₂) (var 0)))) :
    Γ ⊢[PRAAx] tauVec p m H g b₁ A₁ ≐ tauVec p m H g b₂ A₂ := by
  refine packed_vectors_eq_of_entries (wordSize p m) _ _
    ⟨tauVecSeqBody, _, rfl⟩ ⟨tauVecSeqBody, _, rfl⟩ ?_
  ipra_enter [hc] with [h] using [subst_tauVec]
  have hq := Prf.allE (var 0) h
  simp only [Fm.subst_imp, subst_lt, ZT.subst_eq, subst_tauSignedCoord, subst_wordSize,
    Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq
  exact (tauVec_at _ _ _ _ _ _ _ hc).eqTrans
    ((ztToRat_congr (hq.impE hc)).eqTrans (tauVec_at _ _ _ _ _ _ _ hc).eqSymm)

private theorem tauCoordTermZB_unit_zero_of_ne {k : ℕ} {Δ : List (Fm PTm k)}
    {p m H g b c e : PTm k}
    (hp : Δ ⊢[PRAAx] prime p) (hf : Δ ⊢[PRAAx] valid p m H)
    (hg : Δ ⊢[PRAAx] generator p m H g)
    (he : Δ ⊢[PRAAx] lt e (wordSize p m)) (hne : Δ ⊢[PRAAx] neg (e ≐ zero)) :
    Δ ⊢[PRAAx] ZT.eq (tauCoordTermZB.val e (tauCoordData p m H g b (unit p m) c)) (ZT.ofNat zero) := by
  have he_pos : Δ ⊢[PRAAx] le one e := OrderTactics.one_le_of_ne_zero hne
  have hv_e := (expLabel_valid hf hg (e := e)).andE₁
  have hne_e := expLabel_ne_linear_one_of_pos hf hg he_pos he
  have hzero_e := primaryValue_at_unit_other hp hv_e hf.andE₂.andE₁ hne_e
  exact zt_eq_trans (tauCoordTermZB_val p m H g b (unit p m) c e)
    (zt_eq_trans (zt_mul_congr zt_eq_refl hzero_e) (zt_eq_mul_zero_right _))

private theorem tauCoordTermZB_zero_of_not_isGL {k : ℕ} {Δ : List (Fm PTm k)}
    {p m H g b A c e : PTm k}
    (hf : Δ ⊢[PRAAx] valid p m H) (hg : Δ ⊢[PRAAx] generator p m H g)
    (hnt : Δ ⊢[PRAAx] frameTest p m m A ≐ zero) :
    Δ ⊢[PRAAx] ZT.eq (tauCoordTermZB.val e (tauCoordData p m H g b A c)) (ZT.ofNat zero) := by
  have hv := expLabel_valid hf hg (e := e)
  have hoff : Δ ⊢[PRAAx] primarySupport p m m
      (expDegree p m H g e) (expLower p m H g e) A ≐ zero := by
    refine .orE (primarySupport_cases p m m (expDegree p m H g e) (expLower p m H g e) A) Prf.hyp0 ?_
    exact .botE _ (Foundations.BoundedReflection.one_ne_zero _
      ((primary_unit hv.andE₁.wk hv.andE₂.andE₁.wk Prf.hyp0).eqSymm.eqTrans hnt.wk))
  exact zt_eq_trans (tauCoordTermZB_val p m H g b A c e)
    (zt_eq_trans (zt_mul_congr zt_eq_refl (primary_off hoff)) (zt_eq_mul_zero_right _))

private theorem tauCoordTermZB_dilate_eq {k : ℕ} {Δ : List (Fm PTm k)}
    {p m H g b u A c e : PTm k}
    (hM : Δ ⊢[PRAAx] le one (wordSize p m))
    (hu : Δ ⊢[PRAAx] gcd u (wordSize p m) ≐ one)
    (hc : Δ ⊢[PRAAx] lt c (wordSize p m)) :
    let M := wordSize p m
    Δ ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.val e (tauCoordData p m H g (u * b) A (rem (u * c) M)))
      (tauCoordTermZB.val e (tauCoordData p m H g b A c)) := by
  intro M
  have hMp := pos_of_one_le hM
  have ha : Δ ⊢[PRAAx] (u * b) * e ≐ u * (b * e) := by ipra_ring
  have heqb : Δ ⊢[PRAAx] eqb (rem ((u * b) * e) M) (rem (u * c) M) ≐ eqb (rem (b * e) M) c := by
    refine .orE (eq_or_ne (rem (b * e) M) c) ?_ ?_
    · have h1 := (congrAp2 remF ha.wk (.eqRefl M)).eqTrans
        (Foundations.ChineseRemainder.rem_mul_congr_both (x := u) (y := u) (x' := b * e) (y' := c)
          hMp.wk (.eqRefl (rem u M))
          (Prf.hyp0.eqTrans (Division.div_mod_of_lt hMp.wk hc.wk).andE₂.eqSymm))
      exact (eqb_of_eq h1).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
    · have h1 : neg (rem (b * e) M ≐ c) :: Δ ⊢[PRAAx]
          neg (rem ((u * b) * e) M ≐ rem (u * c) M) := by
        refine .impI ?_
        let Δ2 := (rem ((u * b) * e) M ≐ rem (u * c) M) :: neg (rem (b * e) M ≐ c) :: Δ
        have hmul_eq : Δ2 ⊢[PRAAx] rem (u * (b * e)) M ≐ rem (u * c) M :=
          (congrAp2 remF (Prf.wk (ψ := _) (Prf.wk (ψ := _) ha)).eqSymm (.eqRefl M)).eqTrans Prf.hyp0
        have hcan := rem_mul_unit_cancel (Γ := Δ2) hM.wk.wk hu.wk.wk hmul_eq
        exact Prf.hyp1.impE (hcan.eqTrans (Division.div_mod_of_lt (Γ := Δ2) hMp.wk.wk hc.wk.wk).andE₂)
      exact (eqb_of_ne h1).eqTrans (eqb_of_ne Prf.hyp0).eqSymm
  exact zt_eq_trans (tauCoordTermZB_val p m H g (u * b) A (rem (u * c) M) e)
    (zt_eq_trans (zt_mul_congr (zt_ofNat_congr heqb) zt_eq_refl)
      (zt_eq_symm (tauCoordTermZB_val p m H g b A c e)))

private theorem tauCoordTermZB_frob_shift_eq {k : ℕ} {Δ : List (Fm PTm k)}
    {p m H g b A c e : PTm k}
    (hf : Δ ⊢[PRAAx] valid p m H) (hg : Δ ⊢[PRAAx] generator p m H g) :
    let M := wordSize p m
    let ep := rem (e * p) M
    Δ ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.val e (tauCoordData p m H g (b * p) A c))
      (tauCoordTermZB.val ep (tauCoordData p m H g b A c)) := by
  intro M ep
  have hM : Δ ⊢[PRAAx] le one M :=
    wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  have hMp := pos_of_one_le hM
  have hexp_p : Δ ⊢[PRAAx] inst2 exponents one (minIndices p m e) ≐ ep :=
    (exponent_at p m e one).eqTrans
      (congrAp2 remF (congrMul (.eqRefl e) (pw_one p)) (.eqRefl M))
  have hlbl_eq : Δ ⊢[PRAAx] expLabel p m H g e ≐ expLabel p m H g ep :=
    (expLabel_eq_code p m H g e).eqTrans
      ((label_on_orbit hf hg.andE₁ hexp_p).eqTrans
        (expLabel_eq_code p m H g ep).eqSymm)
  have hd_eq : Δ ⊢[PRAAx] expDegree p m H g e ≐ expDegree p m H g ep :=
    (fst_pair _ _).eqSymm.eqTrans ((congrFst hlbl_eq).eqTrans (fst_pair _ _))
  have hl_eq : Δ ⊢[PRAAx] expLower p m H g e ≐ expLower p m H g ep :=
    (snd_pair _ _).eqSymm.eqTrans ((congrSnd hlbl_eq).eqTrans (snd_pair _ _))
  have hrem_eq : Δ ⊢[PRAAx] rem ((b * p) * e) M ≐ rem (b * ep) M :=
    (congrAp2 remF (by ipra_ring : Δ ⊢[PRAAx] (b * p) * e ≐ b * (e * p)) (.eqRefl M)).eqTrans
      (Foundations.ChineseRemainder.rem_mul_congr_both (x := b) (y := b) (x' := e * p) (y' := ep)
        hMp (.eqRefl (rem b M)) (rem_idem (x := e * p) hMp).eqSymm)
  have hvp_eq : Δ ⊢[PRAAx] ZT.eq
      (primaryValue p m (expDegree p m H g e) (expLower p m H g e) A)
      (primaryValue p m (expDegree p m H g ep) (expLower p m H g ep) A) := by
    ipra_rw [hd_eq, hl_eq] using [ZT.subst_eq, subst_primaryValue]
    exact zt_eq_refl
  exact zt_eq_trans (tauCoordTermZB_val p m H g (b * p) A c e)
    (zt_eq_trans (zt_mul_congr (zt_ofNat_congr (congrEqb hrem_eq (.eqRefl c))) hvp_eq)
      (zt_eq_symm (tauCoordTermZB_val p m H g b A c ep)))

/-- Identity evaluation of `tauVec`:
`tauVec p m H g b I_m ≐ (∏_{i=1}^{m-1} (p^i - 1)) · [0]`. -/
theorem tauVec_at_unit {p m H g b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] valid p m H)
    (hg : Γ ⊢[PRAAx] generator p m H g) :
    let M := wordSize p m
    Γ ⊢[PRAAx] tauVec p m H g b (unit p m) ≐
      rationalScale M (natCode (reduced p (pred m))) (rationalBasis M zero) := by
  intro M
  have hM : Γ ⊢[PRAAx] le one M :=
    wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  refine packed_vectors_eq_of_entries M _ _
    ⟨tauVecSeqBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  dsimp only [M] at hM ⊢
  ipra_enter [hc] with [hp, hf, hg, hM] using [subst_tauVec, subst_rationalScale,
    subst_natCode, subst_reduced, PTm.subst_pred, subst_rationalBasis, subst_wordSize]
  let c : PTm (n + 1) := var 0
  let p' := Syn.shift p; let m' := Syn.shift m; let H' := Syn.shift H
  let g' := Syn.shift g; let b' := Syn.shift b; let M' := wordSize p' m'
  let Δ := lt c M' :: Γ.map Fm.shift
  have hsum_single : Δ ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.sum M' (tauCoordData p' m' H' g' b' (unit p' m') c))
      (tauCoordTermZB.val zero (tauCoordData p' m' H' g' b' (unit p' m') c)) := by
    have hM0 : Δ ⊢[PRAAx] lt zero M' := by
      dsimp only [Δ, c, M', p', m', Syn.shift, wordSize, lt, one]
      exact hM
    refine zt_sum_eq_single hM0 ?_
    ipra_enter [he] with [hp, hf, hg] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat]
    refine .impI ?_
    have he' := Prf.wk (ψ := neg ((var 0 : PTm (n + 2)) ≐ zero)) he
    have he'' : (neg ((var 0 : PTm (n + 2)) ≐ zero) :: lt (var 0) (Syn.shift M') :: List.map Fm.shift Δ) ⊢[PRAAx]
        lt (var 0) (wordSize (Syn.shift p') (Syn.shift m')) := by
      simpa only [M', p', m', subst_wordSize, Syn.shift] using he'
    exact tauCoordTermZB_unit_zero_of_ne hp.wk hf.wk hg.wk he'' Prf.hyp0
  have h0_val : Δ ⊢[PRAAx] ZT.eq
      (tauSignedCoord p' m' H' g' b' (unit p' m') c)
      (ZT.ofNat (eqb zero c * reduced p' (pred m'))) := by
    have hz := expLabel_at_zero (g := g') hf
    have hlin : Δ ⊢[PRAAx] ZT.eq
        (primaryValue p' m' (expDegree p' m' H' g' zero) (expLower p' m' H' g' zero) (unit p' m'))
        (alternatingProduct p' (pred m')) := by
      have hp1 := primaryValue_at_unit_linear_one (m := m') hp
      have hpw1 : Δ ⊢[PRAAx] pw p' one ≐ p' := pw_one p'
      have hcg : Δ ⊢[PRAAx] ZT.eq
          (primaryValue p' m' (expDegree p' m' H' g' zero) (expLower p' m' H' g' zero) (unit p' m'))
          (primaryValue p' m' one (monus p' one) (unit p' m')) := by
        ipra_rw [hz.andE₁, hz.andE₂] using [ZT.subst_eq, subst_primaryValue]
        exact zt_eq_refl
      have hpw_alt : Δ ⊢[PRAAx] ZT.eq (alternatingProduct (pw p' one) (pred m'))
          (alternatingProduct p' (pred m')) := by
        ipra_rw [hpw1] using [ZT.subst_eq, Combinatorics.FrameMoments.subst_alternatingProduct]
        exact zt_eq_refl
      exact zt_eq_trans hcg (zt_eq_trans hp1 hpw_alt)
    have hrem0 : Δ ⊢[PRAAx] rem (b' * zero) M' ≐ zero :=
      (congrAp2 remF (mul_zero b') (.eqRefl M')).eqTrans (rem_zero M')
    have ht0 := zt_eq_trans (tauCoordTermZB_val p' m' H' g' b' (unit p' m') c zero)
      (zt_mul_congr (zt_ofNat_congr (congrEqb hrem0 (.eqRefl c))) hlin)
    have hsq := sign_square (Γ := Δ) (pred m')
    refine zt_eq_trans (zt_mul_congr zt_eq_refl (zt_eq_trans hsum_single ht0)) (ZT.derive ?_)
    unfold alternatingProduct
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    have hsqZ := ZT.toZ_eq hsq
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at hsqZ
    linear_combination Groth.ι (Q.mk Δ (eqb zero c)) * Groth.ι (Q.mk Δ (reduced p' (pred m'))) * hsqZ
  have hL := (tauVec_at p' m' H' g' b' (unit p' m') c hc).eqTrans
    ((ztToRat_congr h0_val).eqTrans (ztToRat_ofNat _))
  have hR := (rational_scale_at M' (natCode (reduced p' (pred m'))) (rationalBasis M' zero) c hc).eqTrans
    (multiply_congr (.eqRefl _) (rational_basis_at M' zero c hc))
  refine .orE (eq_or_ne c zero) ?_ ?_
  · let Δ0 := (c ≐ zero) :: Δ
    have hc0 : Δ0 ⊢[PRAAx] c ≐ zero := Prf.hyp0
    have h1 := (Prf.wk (ψ := c ≐ zero) hL).eqTrans
      (natCode_congr ((congrMul (eqb_of_eq hc0.eqSymm) (.eqRefl _)).eqTrans (one_mul _)))
    have hb1 : Δ0 ⊢[PRAAx] natCode (eqb c zero) ≐ natCode one :=
      natCode_congr (eqb_of_eq hc0)
    have h2 := (Prf.wk (ψ := c ≐ zero) hR).eqTrans ((multiply_congr (.eqRefl _) hb1).eqTrans
      ((RationalDivision.multiply_one_right _).eqTrans
        (normalize_fixed_point _ (natCode_well_formed _))))
    exact h1.eqTrans h2.eqSymm
  · let Δ1 := neg (c ≐ zero) :: Δ
    have hcne : Δ1 ⊢[PRAAx] neg (c ≐ zero) := Prf.hyp0
    have h0ne : Δ1 ⊢[PRAAx] neg (zero ≐ c) := .impI (hcne.wk.impE Prf.hyp0.eqSymm)
    have h1 := (Prf.wk (ψ := neg (c ≐ zero)) hL).eqTrans
      (natCode_congr ((congrMul (eqb_of_ne h0ne) (.eqRefl _)).eqTrans (zero_mul _)))
    have hb0 : Δ1 ⊢[PRAAx] natCode (eqb c zero) ≐ natCode zero :=
      natCode_congr (eqb_of_ne hcne)
    have h2 := (Prf.wk (ψ := neg (c ≐ zero)) hR).eqTrans
      ((multiply_congr (.eqRefl _) (hb0.eqTrans natCode_zero_eq_scalarZero)).eqTrans
        (RationalDivision.multiply_zero_right _))
    exact h1.eqTrans (natCode_zero_eq_scalarZero.eqTrans h2.eqSymm)

/-- Conjugation invariance of `tauVec` under any `basisChange p m P L`. -/
theorem tauVec_conjugate_eq {p m H g b P L A : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (hbc : Γ ⊢[PRAAx] basisChange p m P L) :
    Γ ⊢[PRAAx] tauVec p m H g b (conjugate p m L P A) ≐ tauVec p m H g b A := by
  refine tauVec_eq_of_signed_eq ?_
  ipra_enter [hc] with [hf, hg, hbc] using [ZT.subst_eq, subst_tauSignedCoord, subst_conjugate]
  refine zt_mul_congr zt_eq_refl (zt_sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [he] with [hf, hg, hbc] using [ZT.subst_eq, ZB.subst_val]
  have hve := (expLabel_valid (e := var 0) hf hg).andE₁
  have hpc := (primary_conjugate_eq (A := Syn.shift (Syn.shift A)) hve hbc).andE₁
  exact zt_eq_trans (tauCoordTermZB_val _ _ _ _ _ _ _ _)
    (zt_eq_trans (zt_mul_congr zt_eq_refl hpc) (zt_eq_symm (tauCoordTermZB_val _ _ _ _ _ _ _ _)))

/-- Support of `tauVec`: vanishes on every non-invertible matrix (`frameTest p m m A = 0`). -/
theorem tauVec_zero_of_not_isGL {p m H g b A : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (hnt : Γ ⊢[PRAAx] frameTest p m m A ≐ zero) :
    Γ ⊢[PRAAx] tauVec p m H g b A ≐ rationalZero (wordSize p m) := by
  refine packed_vectors_eq_of_entries (wordSize p m) _ _
    ⟨tauVecSeqBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hf, hg, hnt] using [subst_tauVec, subst_rationalZero, subst_wordSize]
  have hsum0 : (lt (var 0) (wordSize (Syn.shift p) (Syn.shift m)) :: Γ.map Fm.shift) ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.sum (wordSize (Syn.shift p) (Syn.shift m))
        (tauCoordData (Syn.shift p) (Syn.shift m) (Syn.shift H) (Syn.shift g) (Syn.shift b) (Syn.shift A) (var 0)))
      (ZT.ofNat zero) := by
    refine zt_sum_eq_zero_of_all_zero _ _ _ ?_
    ipra_enter [he] with [hf, hg, hnt] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat]
    exact tauCoordTermZB_zero_of_not_isGL hf hg hnt
  have h0 := zt_eq_trans
    (zt_mul_congr (zt_eq_refl (a := sign (pred (Syn.shift m)))) hsum0)
    (zt_eq_mul_zero_right _)
  exact (tauVec_at _ _ _ _ _ _ _ hc).eqTrans
    ((ztToRat_congr h0).eqTrans (ztToRat_zero.eqTrans
      (natCode_zero_eq_scalarZero.eqTrans (rational_zero_at _ _ hc).eqSymm)))

/-- Unit-dilation equivariance of `tauVec`: for `gcd u M = 1`,
`dilate M u (tauVec p m H g (u * b) A) ≐ tauVec p m H g b A`. -/
theorem tauVec_dilate {p m H g b u A : PTm n}
    (hM : Γ ⊢[PRAAx] le one (wordSize p m))
    (hu : Γ ⊢[PRAAx] gcd u (wordSize p m) ≐ one) :
    let M := wordSize p m
    Γ ⊢[PRAAx] dilate M u (tauVec p m H g (u * b) A) ≐ tauVec p m H g b A := by
  intro M
  have hMp := pos_of_one_le hM
  refine packed_vectors_eq_of_entries M _ _
    ⟨_, _, rfl⟩ ⟨tauVecSeqBody, _, rfl⟩ ?_
  dsimp only [M]
  ipra_enter [hc] with [hM, hMp] using [subst_dilate, subst_tauVec, PTm.subst_mul, subst_wordSize]
  let c : PTm (n + 1) := var 0
  let p' := Syn.shift p; let m' := Syn.shift m; let H' := Syn.shift H
  let g' := Syn.shift g; let b' := Syn.shift b; let u' := Syn.shift u
  let A' := Syn.shift A; let M' := wordSize p' m'
  have hu1 : (lt c M' :: Γ.map Fm.shift) ⊢[PRAAx] gcd u' M' ≐ one := by
    simpa only [u', M', p', m', subst_wordSize, Syn.shift] using Prf.wk (ψ := lt c M') (Gcd.shift_coprime hu)
  have huc_lt : _ ⊢[PRAAx] lt (rem (u' * c) M') M' := rem_lt_local hMp
  have hL := (dilate_at u' (tauVec p' m' H' g' (u' * b') A') hc).eqTrans
    (tauVec_at p' m' H' g' (u' * b') A' (rem (u' * c) M') huc_lt)
  have hR := tauVec_at p' m' H' g' b' A' c hc
  have hbody : (lt c M' :: Γ.map Fm.shift) ⊢[PRAAx] Fm.all
      (lt (var 0) (Syn.shift M') ⟶
        ZT.eq (tauCoordTermZB.val (var 0) (Syn.shift (tauCoordData p' m' H' g' (u' * b') A' (rem (u' * c) M'))))
              (tauCoordTermZB.val (var 0) (Syn.shift (tauCoordData p' m' H' g' b' A' c)))) := by
    ipra_enter [he] with [hM, hc] using [ZT.subst_eq, ZB.subst_val, subst_tauCoordData, subst_rem, PTm.subst_mul, subst_wordSize]
    have hu2 : (lt (var 0) (Syn.shift M') :: lt (Syn.shift c) (Syn.shift M') :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
        gcd (Syn.shift u') (wordSize (Syn.shift p') (Syn.shift m')) ≐ one := by
      have htmp := Prf.wk (ψ := lt (var 0) (Syn.shift M')) (Gcd.shift_coprime hu1)
      simpa only [List.map_cons, List.map_map, Fm.shift, subst_lt, subst_wordSize, Syn.shift, M'] using htmp
    have hres := tauCoordTermZB_dilate_eq (p := Syn.shift p') (m := Syn.shift m') (H := Syn.shift H')
      (g := Syn.shift g') (b := Syn.shift b') (u := Syn.shift u') (A := Syn.shift A') (c := Syn.shift c) (e := var 0)
      hM hu2 hc
    have hM_eq : wordSize (Syn.shift p') (Syn.shift m') = Syn.subst (fun i => var i.succ) M' :=
      (subst_wordSize (fun i => var i.succ) p' m').symm
    dsimp only at hres
    rwa [hM_eq] at hres
  have hsum_eq := zt_sum_congr_bounded tauCoordTermZB tauCoordTermZB M'
    (tauCoordData p' m' H' g' (u' * b') A' (rem (u' * c) M'))
    (tauCoordData p' m' H' g' b' A' c) hbody
  have hsc_eq : (lt c M' :: Γ.map Fm.shift) ⊢[PRAAx] ZT.eq
      (tauSignedCoord p' m' H' g' (u' * b') A' (rem (u' * c) M'))
      (tauSignedCoord p' m' H' g' b' A' c) :=
    zt_mul_congr zt_eq_refl hsum_eq
  exact hL.eqTrans ((ztToRat_congr hsc_eq).eqTrans hR.eqSymm)


private theorem tauCoordTermZB_fp_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b A c e : PTm k) :
    let fp : ZB :=
      ⟨inst2 tauCoordTermZB.pos (rem (var 0 * fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1))),
       inst2 tauCoordTermZB.neg (rem (var 0 * fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))⟩
    let M := wordSize p m
    Δ ⊢[PRAAx] ZT.eq
      (fp.val e (pairT p (pairT M (tauCoordData p m H g b A c))))
      (tauCoordTermZB.val (rem (e * p) M) (tauCoordData p m H g b A c)) := by
  intro fp M
  let z := tauCoordData p m H g b A c
  let w := pairT p (pairT M z)
  have hp1 : Δ ⊢[PRAAx] fstT w ≐ p := fst_pair p (pairT M z)
  have hM1 : Δ ⊢[PRAAx] fstT (sndT w) ≐ M :=
    (congrFst (snd_pair (Γ := Δ) p (pairT M z))).eqTrans (fst_pair (Γ := Δ) M z)
  have hz1 : Δ ⊢[PRAAx] sndT (sndT w) ≐ z :=
    (congrSnd (snd_pair (Γ := Δ) p (pairT M z))).eqTrans (snd_pair (Γ := Δ) M z)
  have hidx : Δ ⊢[PRAAx] rem (e * fstT w) (fstT (sndT w)) ≐ rem (e * p) M :=
    congrAp2 remF (congrMul (.eqRefl e) hp1) hM1
  have hpos := congrInst2 tauCoordTermZB.pos hidx hz1
  have hneg := congrInst2 tauCoordTermZB.neg hidx hz1
  apply ZT.derive
  have hpeq : Syn.subst ![e, w] fp.pos = inst2 tauCoordTermZB.pos (rem (e * fstT w) (fstT (sndT w))) (sndT (sndT w)) := by
    simp only [fp, subst_inst2, subst_rem, PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hneq : Syn.subst ![e, w] fp.neg = inst2 tauCoordTermZB.neg (rem (e * fstT w) (fstT (sndT w))) (sndT (sndT w)) := by
    simp only [fp, subst_inst2, subst_rem, PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  change ZT.toZ Δ (ZT.mk (Syn.subst ![e, w] fp.pos) (Syn.subst ![e, w] fp.neg)) = _
  rw [hpeq, hneq]
  simp only [ZB.val, ZT.toZ, natEq hpos, natEq hneg]
  rfl

/-- Frobenius shift invariance of `tauVec`: `tauVec p m H g (b * p) A ≐ tauVec p m H g b A`. -/
theorem tauVec_frob_shift {p m H g b A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] valid p m H)
    (hg : Γ ⊢[PRAAx] generator p m H g) :
    Γ ⊢[PRAAx] tauVec p m H g (b * p) A ≐ tauVec p m H g b A := by
  have hM : Γ ⊢[PRAAx] le one (wordSize p m) :=
    wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  refine tauVec_eq_of_signed_eq ?_
  ipra_enter [hc] with [hp, hf, hg, hM] using [ZT.subst_eq, subst_tauSignedCoord, PTm.subst_mul, subst_wordSize]
  let p' := Syn.shift p; let m' := Syn.shift m; let H' := Syn.shift H; let g' := Syn.shift g
  let b' := Syn.shift b; let A' := Syn.shift A; let c : PTm (n + 1) := var 0
  let M' := wordSize p' m'
  have hgcd' : (lt c M' :: Γ.map Fm.shift) ⊢[PRAAx] gcd p' M' ≐ one :=
    gcd_prime_wordSize_eq_one hp hf.andE₂.andE₁
  have hreidx := zt_sum_mulMod_reindex tauCoordTermZB (M := M') (u := p')
    (x := tauCoordData p' m' H' g' b' A' c) hM hgcd'
  refine zt_mul_congr zt_eq_refl (zt_eq_trans ?_ (zt_eq_symm hreidx))
  refine zt_sum_congr_bounded _ _ M' _ _ ?_
  ipra_enter [he] with [hf, hg] using [ZT.subst_eq, ZB.subst_val]
  have hM_eq : wordSize (Syn.shift p') (Syn.shift m') = Syn.subst (fun i => var i.succ) M' :=
    (subst_wordSize (fun i => var i.succ) p' m').symm
  have hL := tauCoordTermZB_frob_shift_eq (b := Syn.shift b') (A := Syn.shift A')
    (c := Syn.shift c) (e := var 0) hf hg
  dsimp only at hL
  refine zt_eq_trans hL (zt_eq_symm ?_)
  rw [← hM_eq]
  exact tauCoordTermZB_fp_val (Syn.shift p') (Syn.shift m') (Syn.shift H')
    (Syn.shift g') (Syn.shift b') (Syn.shift A') (Syn.shift c) (var 0)

/-! ## Section 3 — Parabolic / unipotent cancellation of `tauVec` -/

/-- Packed parameter tuple for `triTauBody`: `(p, N, H, g, b, m, t, D, T)`. -/
def triTauParam (p N H g b m t D T : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT H g)) (pairT (pairT b m) (pairT t (pairT D T)))

ipra_subst triTauParam [subst_pairT]

/-- Summand body `X ↦ tauVec p N H g b (triangular p N m t D X T)`. -/
def triTauBody : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  let p := fstT (fstT l)
  let N := sndT (fstT l)
  let H := fstT (sndT l)
  let g := sndT (sndT l)
  let b := fstT (fstT r)
  let m := sndT (fstT r)
  let t := fstT (sndT r)
  let D := fstT (sndT (sndT r))
  let T := sndT (sndT (sndT r))
  tauVec p N H g b (triangular p N m t D (var 0) T)

theorem triTauBody_at (p N H g b m t D T X : PTm n) :
    Γ ⊢[PRAAx] inst2 triTauBody X (triTauParam p N H g b m t D T) ≐
      tauVec p N H g b (triangular p N m t D X T) := by
  let z := triTauParam p N H g b m t D T
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ N :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hH : Γ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ H :=
    (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Γ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ g :=
    (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ b :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hm : Γ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ m :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have ht : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ t :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hD : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT z))) ≐ D :=
    (congrFst (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
      ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hT : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT z))) ≐ T :=
    (congrSnd (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
      ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  change Γ ⊢[PRAAx] Syn.subst ![X, z] triTauBody ≐ _
  simp only [triTauBody, subst_tauVec, subst_triangular, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (tauVec (var 0) (var 1) (var 2) (var 3) (var 4)
      (triangular (var 0) (var 1) (var 5) (var 6) (var 7) (var 9) (var 8)) : PTm 10)
    with [hp, hN, hH, hg, hb, hm, ht, hD, hT, .eqRefl X] using [subst_tauVec, subst_triangular]

private def twoBlockB3 : ZB3 :=
  let w := fstT (var 2)
  let p1 := fstT (fstT (fstT w))
  let N1 := sndT (fstT (fstT w))
  let H1 := fstT (sndT (fstT w))
  let g1 := sndT (sndT (fstT w))
  let b1 := fstT (fstT (sndT w))
  let m1 := sndT (fstT (sndT w))
  let t1 := fstT (sndT (sndT w))
  let D1 := fstT (sndT (sndT (sndT w)))
  let T1 := sndT (sndT (sndT (sndT w)))
  let dat := tauCoordData p1 N1 H1 g1 b1 (triangular p1 N1 m1 t1 D1 (var 1) T1) (sndT (var 2))
  { pos := inst2 tauCoordTermZB.pos (var 0) dat,
    neg := inst2 tauCoordTermZB.neg (var 0) dat }

private theorem twoBlockB3_val {k : ℕ} {Δk : List (Fm PTm k)}
    (p1 N1 H1 g1 b1 m1 t1 D1 T1 c1 X1 e1 : PTm k) :
    Δk ⊢[PRAAx] ZT.eq (ZB3.val twoBlockB3 e1 X1 (pairT (triTauParam p1 N1 H1 g1 b1 m1 t1 D1 T1) c1))
      (tauCoordTermZB.val e1 (tauCoordData p1 N1 H1 g1 b1 (triangular p1 N1 m1 t1 D1 X1 T1) c1)) := by
  let u := triTauParam p1 N1 H1 g1 b1 m1 t1 D1 T1
  let w := pairT u c1
  have hu : Δk ⊢[PRAAx] fstT w ≐ u := fst_pair u c1
  have hc1 : Δk ⊢[PRAAx] sndT w ≐ c1 := snd_pair u c1
  have hp1 : Δk ⊢[PRAAx] fstT (fstT (fstT (fstT w))) ≐ p1 :=
    (congrFst (congrFst (congrFst hu))).eqTrans
      ((congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hN1 : Δk ⊢[PRAAx] sndT (fstT (fstT (fstT w))) ≐ N1 :=
    (congrSnd (congrFst (congrFst hu))).eqTrans
      ((congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hH1 : Δk ⊢[PRAAx] fstT (sndT (fstT (fstT w))) ≐ H1 :=
    (congrFst (congrSnd (congrFst hu))).eqTrans
      ((congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hg1 : Δk ⊢[PRAAx] sndT (sndT (fstT (fstT w))) ≐ g1 :=
    (congrSnd (congrSnd (congrFst hu))).eqTrans
      ((congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have hb1 : Δk ⊢[PRAAx] fstT (fstT (sndT (fstT w))) ≐ b1 :=
    (congrFst (congrFst (congrSnd hu))).eqTrans
      ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hm1 : Δk ⊢[PRAAx] sndT (fstT (sndT (fstT w))) ≐ m1 :=
    (congrSnd (congrFst (congrSnd hu))).eqTrans
      ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have ht1 : Δk ⊢[PRAAx] fstT (sndT (sndT (fstT w))) ≐ t1 :=
    (congrFst (congrSnd (congrSnd hu))).eqTrans
      ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hD1 : Δk ⊢[PRAAx] fstT (sndT (sndT (sndT (fstT w)))) ≐ D1 :=
    (congrFst (congrSnd (congrSnd (congrSnd hu)))).eqTrans
      ((congrFst (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
        ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))))
  have hT1 : Δk ⊢[PRAAx] sndT (sndT (sndT (sndT (fstT w)))) ≐ T1 :=
    (congrSnd (congrSnd (congrSnd (congrSnd hu)))).eqTrans
      ((congrSnd (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
        ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))))
  have htri : Δk ⊢[PRAAx]
      triangular (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
        (sndT (fstT (sndT (fstT w)))) (fstT (sndT (sndT (fstT w))))
        (fstT (sndT (sndT (sndT (fstT w))))) X1 (sndT (sndT (sndT (sndT (fstT w))))) ≐
      triangular p1 N1 m1 t1 D1 X1 T1 := by
    ipra_congr (triangular (var 0) (var 1) (var 2) (var 3) (var 4) (var 6) (var 5) : PTm 7)
      with [hp1, hN1, hm1, ht1, hD1, hT1, .eqRefl X1] using [subst_triangular]
  have hdat : Δk ⊢[PRAAx]
      tauCoordData (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
        (fstT (sndT (fstT (fstT w)))) (sndT (sndT (fstT (fstT w))))
        (fstT (fstT (sndT (fstT w))))
        (triangular (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
          (sndT (fstT (sndT (fstT w)))) (fstT (sndT (sndT (fstT w))))
          (fstT (sndT (sndT (sndT (fstT w))))) X1 (sndT (sndT (sndT (sndT (fstT w))))))
        (sndT w) ≐
      tauCoordData p1 N1 H1 g1 b1 (triangular p1 N1 m1 t1 D1 X1 T1) c1 := by
    ipra_congr (tauCoordData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [hp1, hN1, hH1, hg1, hb1, htri, hc1] using [subst_tauCoordData]
  have hpos := congrInst2 tauCoordTermZB.pos (.eqRefl e1) hdat
  have hneg := congrInst2 tauCoordTermZB.neg (.eqRefl e1) hdat
  apply ZT.derive
  change ZT.toZ Δk (ZT.mk (Syn.subst ![e1, X1, w] twoBlockB3.pos) (Syn.subst ![e1, X1, w] twoBlockB3.neg)) = _
  simp only [twoBlockB3, subst_inst2, subst_tauCoordData, subst_triangular, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ZT.toZ, ZB.val, natEq hpos, natEq hneg]

private theorem twoBlockB3_col_eq {k : ℕ} {Δk : List (Fm PTm k)}
    (p1 N1 H1 g1 b1 m1 t1 D1 T1 c1 X1 : PTm k) :
    let M1 := wordSize p1 N1
    let z1 := pairT (triTauParam p1 N1 H1 g1 b1 m1 t1 D1 T1) c1
    Δk ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.sum M1 (tauCoordData p1 N1 H1 g1 b1 (triangular p1 N1 m1 t1 D1 X1 T1) c1))
      (twoBlockB3.cols.val X1 (pairT M1 z1)) := by
  intro M1 z1
  have hcol := ZB3.cols_val (Γ := Δk) twoBlockB3 X1 M1 z1
  have hsum : Δk ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.sum M1 (tauCoordData p1 N1 H1 g1 b1 (triangular p1 N1 m1 t1 D1 X1 T1) c1))
      (twoBlockB3.colBody.sum M1 (pairT X1 z1)) := by
    refine zt_sum_congr_bounded tauCoordTermZB twoBlockB3.colBody M1 _ _ ?_
    ipra_enter [_he] using [ZT.subst_eq, ZB.subst_val]
    have hz1 : Syn.subst (fun i => var i.succ) z1 =
        pairT (triTauParam (Syn.shift p1) (Syn.shift N1) (Syn.shift H1) (Syn.shift g1)
          (Syn.shift b1) (Syn.shift m1) (Syn.shift t1) (Syn.shift D1) (Syn.shift T1)) (Syn.shift c1) := by
      simp only [z1, subst_pairT, subst_triTauParam, Syn.shift]
    have hcb := ZB3.colBody_val (Γ := lt (var 0) (Syn.shift M1) :: Δk.map Fm.shift)
      twoBlockB3 (var 0) (Syn.shift X1) (Syn.shift z1)
    have hbv := twoBlockB3_val (Δk := lt (var 0) (Syn.shift M1) :: Δk.map Fm.shift)
      (Syn.shift p1) (Syn.shift N1) (Syn.shift H1) (Syn.shift g1) (Syn.shift b1)
      (Syn.shift m1) (Syn.shift t1) (Syn.shift D1) (Syn.shift T1) (Syn.shift c1) (Syn.shift X1) (var 0)
    exact zt_eq_symm (zt_eq_trans (by simpa only [z1, subst_pairT, subst_triTauParam, Syn.shift] using hcb) hbv)
  exact zt_eq_trans hsum (zt_eq_symm hcol)

private theorem twoBlockB3_row_zero {k : ℕ} {Δk : List (Fm PTm k)}
    {p1 N1 H1 g1 b1 m1 t1 D1 T1 c1 e1 : PTm k}
    (hf : Δk ⊢[PRAAx] valid p1 N1 H1) (hg : Δk ⊢[PRAAx] generator p1 N1 H1 g1)
    (hn : Δk ⊢[PRAAx] N1 ≐ m1 + t1)
    (hm : Δk ⊢[PRAAx] le one m1) (ht : Δk ⊢[PRAAx] le one t1)
    (hD : Δk ⊢[PRAAx] lt D1 (size p1 m1 m1))
    (hT : Δk ⊢[PRAAx] lt T1 (size p1 t1 t1)) :
    Δk ⊢[PRAAx] ZT.eq
      (twoBlockB3.rows.val e1 (pairT (size p1 m1 t1)
        (pairT (triTauParam p1 N1 H1 g1 b1 m1 t1 D1 T1) c1)))
      (ZT.ofNat zero) := by
  let S1 := size p1 m1 t1
  let z1 := pairT (triTauParam p1 N1 H1 g1 b1 m1 t1 D1 T1) c1
  let K := ZT.ofNat (eqb (rem (b1 * e1) (wordSize p1 N1)) c1)
  have hpc := primary_twoBlock_weighted_cancel twoBlockB3.rowBody K
    (p := p1) (N := N1) (d := expDegree p1 N1 H1 g1 e1) (H := expLower p1 N1 H1 g1 e1)
    (m := m1) (t := t1) (D := D1) (T := T1) (y := pairT e1 z1)
    (expLabel_valid hf hg (e := e1)).andE₁ hn hm ht hD hT (by
      ipra_enter [_hX] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
        subst_primaryValue, subst_triangular]
      have hz1 : Syn.shift z1 =
          pairT (triTauParam (Syn.shift p1) (Syn.shift N1) (Syn.shift H1) (Syn.shift g1)
            (Syn.shift b1) (Syn.shift m1) (Syn.shift t1) (Syn.shift D1) (Syn.shift T1)) (Syn.shift c1) := by
        simp only [z1, subst_pairT, subst_triTauParam, Syn.shift]
      have hrb := ZB3.rowBody_val (Γ := lt (var 0) (Syn.shift S1) :: Δk.map Fm.shift)
        twoBlockB3 (Syn.shift e1) (var 0) (Syn.shift z1)
      have hbv := twoBlockB3_val (Δk := lt (var 0) (Syn.shift S1) :: Δk.map Fm.shift)
        (Syn.shift p1) (Syn.shift N1) (Syn.shift H1) (Syn.shift g1) (Syn.shift b1)
        (Syn.shift m1) (Syn.shift t1) (Syn.shift D1) (Syn.shift T1) (Syn.shift c1) (var 0) (Syn.shift e1)
      have htv := tauCoordTermZB_val (Γ := lt (var 0) (Syn.shift S1) :: Δk.map Fm.shift)
        (Syn.shift p1) (Syn.shift N1) (Syn.shift H1) (Syn.shift g1) (Syn.shift b1)
        (triangular (Syn.shift p1) (Syn.shift N1) (Syn.shift m1) (Syn.shift t1)
          (Syn.shift D1) (var 0) (Syn.shift T1)) (Syn.shift c1) (Syn.shift e1)
      rw [hz1] at hrb
      have hcomb := zt_eq_trans hrb (zt_eq_trans hbv htv)
      simpa only [S1, z1, K, ZT.subst_ofNat, subst_eqb_local, subst_rem, PTm.subst_mul,
        subst_wordSize, subst_size, subst_pairT, subst_triTauParam, Syn.shift] using hcomb)
  exact zt_eq_trans (ZB3.rows_val (Γ := Δk) twoBlockB3 e1 S1 z1) hpc

/-- Exact two-block parabolic/unipotent cancellation for `tauVec`:
for `N = m + t` (`m, t ≥ 1`), `D < size p m m`, and `T < size p t t`,
`∑_{X < size p m t} tauVec p N H g b (triangular p N m t D X T) ≐ 0`. -/
theorem tauVec_twoBlock_cancel {p N H g b m t D T : PTm n}
    (hf : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g)
    (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] lt D (size p m m))
    (hT : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] rationalVectorSum triTauBody (wordSize p N) (size p m t)
      (triTauParam p N H g b m t D T) ≐ rationalZero (wordSize p N) := by
  let S := size p m t
  let M := wordSize p N
  let zp := triTauParam p N H g b m t D T
  refine rationalVectorSum_eq_of_entries triTauBody M S zp (rationalZero M) ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hf, hg, hn, hm, ht, hD, hT]
    using [subst_rationalVectorSum, subst_rationalZero, subst_wordSize, subst_size,
           subst_triTauParam]
  let p' := Syn.shift p; let N' := Syn.shift N; let H' := Syn.shift H
  let g' := Syn.shift g; let b' := Syn.shift b; let m' := Syn.shift m
  let t' := Syn.shift t; let D' := Syn.shift D; let T' := Syn.shift T
  let c : PTm (n + 1) := var 0
  let M' := Syn.subst (fun i => var i.succ) M; let S' := size p' m' t'
  let Δ := lt c M' :: Γ.map Fm.shift
  let zB3 := pairT (triTauParam p' N' H' g' b' m' t' D' T') c
  have hsum_rat : Δ ⊢[PRAAx]
      entry (rationalVectorSum triTauBody M' S' (triTauParam p' N' H' g' b' m' t' D' T')) c ≐
      ztToRat (sign (pred N') * twoBlockB3.cols.sum S' (pairT M' zB3)) := by
    refine rationalVectorSum_entry_eq_ztToRat_scaled triTauBody twoBlockB3.cols (sign (pred N')) hc ?_
    ipra_enter [_hX] with [hc] using [subst_entry, subst_inst2, subst_ztToRat, ZT.subst_mul,
      subst_sign, ZB.subst_val, subst_pairT, subst_triTauParam]
    have hM_s : Syn.subst (fun i => var i.succ) M' = wordSize (Syn.shift p') (Syn.shift N') := by
      simp only [M', M, p', N', subst_wordSize, Syn.shift]
    have hz_s : Syn.subst (fun i => var i.succ) zB3 =
        pairT (triTauParam (Syn.shift p') (Syn.shift N') (Syn.shift H') (Syn.shift g')
          (Syn.shift b') (Syn.shift m') (Syn.shift t') (Syn.shift D') (Syn.shift T')) (Syn.shift c) := by
      simp only [zB3, subst_pairT, subst_triTauParam, Syn.shift]
    refine (entry_congr (triTauBody_at (Syn.shift p') (Syn.shift N') (Syn.shift H')
      (Syn.shift g') (Syn.shift b') (Syn.shift m') (Syn.shift t') (Syn.shift D')
      (Syn.shift T') (var 0)) (.eqRefl (Syn.shift c))).eqTrans
      ((tauVec_at (Syn.shift p') (Syn.shift N') (Syn.shift H') (Syn.shift g') (Syn.shift b')
        (triangular (Syn.shift p') (Syn.shift N') (Syn.shift m') (Syn.shift t')
          (Syn.shift D') (var 0) (Syn.shift T')) (Syn.shift c) (hM_s ▸ hc)).eqTrans
      (ztToRat_congr ?_))
    rw [hM_s, hz_s]
    exact zt_mul_congr zt_eq_refl (twoBlockB3_col_eq (Syn.shift p') (Syn.shift N')
      (Syn.shift H') (Syn.shift g') (Syn.shift b') (Syn.shift m') (Syn.shift t')
      (Syn.shift D') (Syn.shift T') (Syn.shift c) (var 0))
  have hcol0 : Δ ⊢[PRAAx] ZT.eq (twoBlockB3.cols.sum S' (pairT M' zB3)) (ZT.ofNat zero) := by
    apply ZT.derive
    rw [← ZB3.toZ_fubini (Γ := Δ) twoBlockB3 M' S' zB3]
    have hrows0 : Δ ⊢[PRAAx] ZT.eq (twoBlockB3.rows.sum M' (pairT S' zB3)) (ZT.ofNat zero) := by
      refine zt_sum_eq_zero_of_all_zero twoBlockB3.rows M' (pairT S' zB3) ?_
      ipra_enter [_he] with [hf, hg, hn, hm, ht, hD, hT]
        using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, subst_pairT]
      have hS_s : Syn.subst (fun i => var i.succ) S' = size (Syn.shift p') (Syn.shift m') (Syn.shift t') := by
        simp only [S', subst_size, Syn.shift]
      have hz_s : Syn.subst (fun i => var i.succ) zB3 =
          pairT (triTauParam (Syn.shift p') (Syn.shift N') (Syn.shift H') (Syn.shift g')
            (Syn.shift b') (Syn.shift m') (Syn.shift t') (Syn.shift D') (Syn.shift T')) (Syn.shift c) := by
        simp only [zB3, subst_pairT, subst_triTauParam, Syn.shift]
      rw [hS_s, hz_s]
      exact twoBlockB3_row_zero hf hg hn hm ht hD hT
    exact ZT.toZ_eq hrows0
  have hzero : Δ ⊢[PRAAx] ZT.eq (sign (pred N') * twoBlockB3.cols.sum S' (pairT M' zB3)) (ZT.ofNat zero) :=
    zt_eq_trans (zt_mul_congr zt_eq_refl hcol0) (zt_eq_mul_zero_right (sign (pred N')))
  have hfin := hsum_rat.eqTrans
    ((ztToRat_congr hzero).eqTrans
      (ztToRat_zero.eqTrans (natCode_zero_eq_scalarZero.eqTrans (rational_zero_at M' c hc).eqSymm)))
  simpa only [S', S, zp, M', M, p', N', H', g', b', m', t', D', T', c,
    subst_size, subst_triTauParam, Syn.shift] using hfin

/-- Packed parameter tuple for `rightCosetTauBody`: `(p, N, P, L, H, g, b, m, t, A)`. -/
def rightCosetTauParam (p N P L H g b m t A : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT P L)) (pairT (pairT H g) (pairT (pairT b m) (pairT t A)))

ipra_subst rightCosetTauParam [subst_pairT]

/-- Summand body `Y ↦ tauVec p N H g b (mul p N N N A (conjUnipotent p N P L m t Y))`. -/
def rightCosetTauBody : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  let p := fstT (fstT l)
  let N := sndT (fstT l)
  let P := fstT (sndT l)
  let L := sndT (sndT l)
  let H := fstT (fstT r)
  let g := sndT (fstT r)
  let b := fstT (fstT (sndT r))
  let m := sndT (fstT (sndT r))
  let t := fstT (sndT (sndT r))
  let A := sndT (sndT (sndT r))
  tauVec p N H g b (mul p N N N A (conjUnipotent p N P L m t (var 0)))

theorem rightCosetTauBody_at (p N P L H g b m t A Y : PTm n) :
    Γ ⊢[PRAAx] inst2 rightCosetTauBody Y (rightCosetTauParam p N P L H g b m t A) ≐
      tauVec p N H g b (mul p N N N A (conjUnipotent p N P L m t Y)) := by
  let z := rightCosetTauParam p N P L H g b m t A
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ N :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hP : Γ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ P :=
    (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hL : Γ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ L :=
    (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hH : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ H :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Γ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ g :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT z))) ≐ b :=
    (congrFst (congrFst (congrSnd (snd_pair _ _)))).eqTrans
      ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hm : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT z))) ≐ m :=
    (congrSnd (congrFst (congrSnd (snd_pair _ _)))).eqTrans
      ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have ht : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT z))) ≐ t :=
    (congrFst (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
      ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hA : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT z))) ≐ A :=
    (congrSnd (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
      ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  change Γ ⊢[PRAAx] Syn.subst ![Y, z] rightCosetTauBody ≐ _
  simp only [rightCosetTauBody, subst_tauVec, subst_mul, subst_conjUnipotent,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (tauVec (var 0) (var 1) (var 4) (var 5) (var 6)
      (mul (var 0) (var 1) (var 1) (var 1) (var 9)
        (conjUnipotent (var 0) (var 1) (var 2) (var 3) (var 7) (var 8) (var 10))) : PTm 11)
    with [hp, hN, hP, hL, hH, hg, hb, hm, ht, hA, .eqRefl Y]
    using [subst_tauVec, subst_mul, subst_conjUnipotent]

private def rightCosetB3 : ZB3 :=
  let w := fstT (var 2)
  let p1 := fstT (fstT (fstT w))
  let N1 := sndT (fstT (fstT w))
  let P1 := fstT (sndT (fstT w))
  let L1 := sndT (sndT (fstT w))
  let H1 := fstT (fstT (sndT w))
  let g1 := sndT (fstT (sndT w))
  let b1 := fstT (fstT (sndT (sndT w)))
  let m1 := sndT (fstT (sndT (sndT w)))
  let t1 := fstT (sndT (sndT (sndT w)))
  let A1 := sndT (sndT (sndT (sndT w)))
  let dat := tauCoordData p1 N1 H1 g1 b1
    (mul p1 N1 N1 N1 A1 (conjUnipotent p1 N1 P1 L1 m1 t1 (var 1))) (sndT (var 2))
  { pos := inst2 tauCoordTermZB.pos (var 0) dat,
    neg := inst2 tauCoordTermZB.neg (var 0) dat }

private theorem rightCosetB3_val {k : ℕ} {Δk : List (Fm PTm k)}
    (p1 N1 P1 L1 H1 g1 b1 m1 t1 A1 c1 Y1 e1 : PTm k) :
    Δk ⊢[PRAAx] ZT.eq (ZB3.val rightCosetB3 e1 Y1 (pairT (rightCosetTauParam p1 N1 P1 L1 H1 g1 b1 m1 t1 A1) c1))
      (tauCoordTermZB.val e1 (tauCoordData p1 N1 H1 g1 b1
        (mul p1 N1 N1 N1 A1 (conjUnipotent p1 N1 P1 L1 m1 t1 Y1)) c1)) := by
  let u := rightCosetTauParam p1 N1 P1 L1 H1 g1 b1 m1 t1 A1
  let w := pairT u c1
  have hu : Δk ⊢[PRAAx] fstT w ≐ u := fst_pair u c1
  have hc1 : Δk ⊢[PRAAx] sndT w ≐ c1 := snd_pair u c1
  have hp1 : Δk ⊢[PRAAx] fstT (fstT (fstT (fstT w))) ≐ p1 :=
    (congrFst (congrFst (congrFst hu))).eqTrans
      ((congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hN1 : Δk ⊢[PRAAx] sndT (fstT (fstT (fstT w))) ≐ N1 :=
    (congrSnd (congrFst (congrFst hu))).eqTrans
      ((congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hP1 : Δk ⊢[PRAAx] fstT (sndT (fstT (fstT w))) ≐ P1 :=
    (congrFst (congrSnd (congrFst hu))).eqTrans
      ((congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hL1 : Δk ⊢[PRAAx] sndT (sndT (fstT (fstT w))) ≐ L1 :=
    (congrSnd (congrSnd (congrFst hu))).eqTrans
      ((congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have hH1 : Δk ⊢[PRAAx] fstT (fstT (sndT (fstT w))) ≐ H1 :=
    (congrFst (congrFst (congrSnd hu))).eqTrans
      ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hg1 : Δk ⊢[PRAAx] sndT (fstT (sndT (fstT w))) ≐ g1 :=
    (congrSnd (congrFst (congrSnd hu))).eqTrans
      ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hb1 : Δk ⊢[PRAAx] fstT (fstT (sndT (sndT (fstT w)))) ≐ b1 :=
    (congrFst (congrFst (congrSnd (congrSnd hu)))).eqTrans
      ((congrFst (congrFst (congrSnd (snd_pair _ _)))).eqTrans
        ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))))
  have hm1 : Δk ⊢[PRAAx] sndT (fstT (sndT (sndT (fstT w)))) ≐ m1 :=
    (congrSnd (congrFst (congrSnd (congrSnd hu)))).eqTrans
      ((congrSnd (congrFst (congrSnd (snd_pair _ _)))).eqTrans
        ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))))
  have ht1 : Δk ⊢[PRAAx] fstT (sndT (sndT (sndT (fstT w)))) ≐ t1 :=
    (congrFst (congrSnd (congrSnd (congrSnd hu)))).eqTrans
      ((congrFst (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
        ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))))
  have hA1 : Δk ⊢[PRAAx] sndT (sndT (sndT (sndT (fstT w)))) ≐ A1 :=
    (congrSnd (congrSnd (congrSnd (congrSnd hu)))).eqTrans
      ((congrSnd (congrSnd (congrSnd (snd_pair _ _)))).eqTrans
        ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))))
  have hmat : Δk ⊢[PRAAx]
      mul (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
        (sndT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
        (sndT (sndT (sndT (sndT (fstT w)))))
        (conjUnipotent (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
          (fstT (sndT (fstT (fstT w)))) (sndT (sndT (fstT (fstT w))))
          (sndT (fstT (sndT (sndT (fstT w))))) (fstT (sndT (sndT (sndT (fstT w))))) Y1) ≐
      mul p1 N1 N1 N1 A1 (conjUnipotent p1 N1 P1 L1 m1 t1 Y1) := by
    ipra_congr (mul (var 0) (var 1) (var 1) (var 1) (var 6)
        (conjUnipotent (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7)) : PTm 8)
      with [hp1, hN1, hP1, hL1, hm1, ht1, hA1, .eqRefl Y1] using [subst_mul, subst_conjUnipotent]
  have hdat : Δk ⊢[PRAAx]
      tauCoordData (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
        (fstT (fstT (sndT (fstT w)))) (sndT (fstT (sndT (fstT w))))
        (fstT (fstT (sndT (sndT (fstT w)))))
        (mul (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
          (sndT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
          (sndT (sndT (sndT (sndT (fstT w)))))
          (conjUnipotent (fstT (fstT (fstT (fstT w)))) (sndT (fstT (fstT (fstT w))))
            (fstT (sndT (fstT (fstT w)))) (sndT (sndT (fstT (fstT w))))
            (sndT (fstT (sndT (sndT (fstT w))))) (fstT (sndT (sndT (sndT (fstT w))))) Y1))
        (sndT w) ≐
      tauCoordData p1 N1 H1 g1 b1 (mul p1 N1 N1 N1 A1 (conjUnipotent p1 N1 P1 L1 m1 t1 Y1)) c1 := by
    ipra_congr (tauCoordData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [hp1, hN1, hH1, hg1, hb1, hmat, hc1] using [subst_tauCoordData]
  have hpos := congrInst2 tauCoordTermZB.pos (.eqRefl e1) hdat
  have hneg := congrInst2 tauCoordTermZB.neg (.eqRefl e1) hdat
  apply ZT.derive
  change ZT.toZ Δk (ZT.mk (Syn.subst ![e1, Y1, w] rightCosetB3.pos) (Syn.subst ![e1, Y1, w] rightCosetB3.neg)) = _
  simp only [rightCosetB3, subst_inst2, subst_tauCoordData, subst_mul, subst_conjUnipotent,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ZT.toZ, ZB.val, natEq hpos, natEq hneg]

private theorem rightCosetB3_col_eq {k : ℕ} {Δk : List (Fm PTm k)}
    (p1 N1 P1 L1 H1 g1 b1 m1 t1 A1 c1 Y1 : PTm k) :
    let M1 := wordSize p1 N1
    let z1 := pairT (rightCosetTauParam p1 N1 P1 L1 H1 g1 b1 m1 t1 A1) c1
    Δk ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.sum M1 (tauCoordData p1 N1 H1 g1 b1
        (mul p1 N1 N1 N1 A1 (conjUnipotent p1 N1 P1 L1 m1 t1 Y1)) c1))
      (rightCosetB3.cols.val Y1 (pairT M1 z1)) := by
  intro M1 z1
  have hcol := ZB3.cols_val (Γ := Δk) rightCosetB3 Y1 M1 z1
  have hsum : Δk ⊢[PRAAx] ZT.eq
      (tauCoordTermZB.sum M1 (tauCoordData p1 N1 H1 g1 b1
        (mul p1 N1 N1 N1 A1 (conjUnipotent p1 N1 P1 L1 m1 t1 Y1)) c1))
      (rightCosetB3.colBody.sum M1 (pairT Y1 z1)) := by
    refine zt_sum_congr_bounded tauCoordTermZB rightCosetB3.colBody M1 _ _ ?_
    ipra_enter [_he] using [ZT.subst_eq, ZB.subst_val]
    have hz1 : Syn.subst (fun i => var i.succ) z1 =
        pairT (rightCosetTauParam (Syn.shift p1) (Syn.shift N1) (Syn.shift P1) (Syn.shift L1)
          (Syn.shift H1) (Syn.shift g1) (Syn.shift b1) (Syn.shift m1) (Syn.shift t1) (Syn.shift A1))
          (Syn.shift c1) := by
      simp only [z1, subst_pairT, subst_rightCosetTauParam, Syn.shift]
    have hcb := ZB3.colBody_val (Γ := lt (var 0) (Syn.shift M1) :: Δk.map Fm.shift)
      rightCosetB3 (var 0) (Syn.shift Y1) (Syn.shift z1)
    have hbv := rightCosetB3_val (Δk := lt (var 0) (Syn.shift M1) :: Δk.map Fm.shift)
      (Syn.shift p1) (Syn.shift N1) (Syn.shift P1) (Syn.shift L1) (Syn.shift H1) (Syn.shift g1)
      (Syn.shift b1) (Syn.shift m1) (Syn.shift t1) (Syn.shift A1) (Syn.shift c1) (Syn.shift Y1) (var 0)
    exact zt_eq_symm (zt_eq_trans (by simpa only [z1, subst_pairT, subst_rightCosetTauParam, Syn.shift] using hcb) hbv)
  exact zt_eq_trans hsum (zt_eq_symm hcol)

private theorem rightCosetB3_row_zero {k : ℕ} {Δk : List (Fm PTm k)}
    {p1 N1 P1 L1 H1 g1 b1 m1 t1 A1 D1 X1 T1 c1 e1 : PTm k}
    (hf : Δk ⊢[PRAAx] valid p1 N1 H1) (hg : Δk ⊢[PRAAx] generator p1 N1 H1 g1)
    (hbc : Δk ⊢[PRAAx] basisChange p1 N1 P1 L1)
    (hn : Δk ⊢[PRAAx] N1 ≐ m1 + t1)
    (hm : Δk ⊢[PRAAx] le one m1) (ht : Δk ⊢[PRAAx] le one t1)
    (hA : Δk ⊢[PRAAx] lt A1 (size p1 N1 N1))
    (hD : Δk ⊢[PRAAx] isGL p1 m1 D1)
    (hX : Δk ⊢[PRAAx] lt X1 (size p1 m1 t1))
    (hT : Δk ⊢[PRAAx] lt T1 (size p1 t1 t1))
    (hconj : Δk ⊢[PRAAx] conjugate p1 N1 L1 P1 A1 ≐ triangular p1 N1 m1 t1 D1 X1 T1) :
    Δk ⊢[PRAAx] ZT.eq
      (rightCosetB3.rows.val e1 (pairT (size p1 m1 t1)
        (pairT (rightCosetTauParam p1 N1 P1 L1 H1 g1 b1 m1 t1 A1) c1)))
      (ZT.ofNat zero) := by
  let S1 := size p1 m1 t1
  let z1 := pairT (rightCosetTauParam p1 N1 P1 L1 H1 g1 b1 m1 t1 A1) c1
  let K := ZT.ofNat (eqb (rem (b1 * e1) (wordSize p1 N1)) c1)
  have hpc := primary_weighted_right_coset_cancel rightCosetB3.rowBody K
    (p := p1) (N := N1) (P := P1) (L := L1)
    (d := expDegree p1 N1 H1 g1 e1) (H := expLower p1 N1 H1 g1 e1)
    (m := m1) (t := t1) (A := A1) (D := D1) (X := X1) (T := T1) (y := pairT e1 z1)
    (expLabel_valid hf hg (e := e1)).andE₁ hbc hn hm ht hA hD hX hT hconj (by
      ipra_enter [_hY] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
        subst_primaryValue, subst_mul, subst_conjUnipotent]
      have hz1 : Syn.shift z1 =
          pairT (rightCosetTauParam (Syn.shift p1) (Syn.shift N1) (Syn.shift P1) (Syn.shift L1)
            (Syn.shift H1) (Syn.shift g1) (Syn.shift b1) (Syn.shift m1) (Syn.shift t1) (Syn.shift A1))
            (Syn.shift c1) := by
        simp only [z1, subst_pairT, subst_rightCosetTauParam, Syn.shift]
      have hrb := ZB3.rowBody_val (Γ := lt (var 0) (Syn.shift S1) :: Δk.map Fm.shift)
        rightCosetB3 (Syn.shift e1) (var 0) (Syn.shift z1)
      have hbv := rightCosetB3_val (Δk := lt (var 0) (Syn.shift S1) :: Δk.map Fm.shift)
        (Syn.shift p1) (Syn.shift N1) (Syn.shift P1) (Syn.shift L1) (Syn.shift H1) (Syn.shift g1)
        (Syn.shift b1) (Syn.shift m1) (Syn.shift t1) (Syn.shift A1) (Syn.shift c1) (var 0) (Syn.shift e1)
      have htv := tauCoordTermZB_val (Γ := lt (var 0) (Syn.shift S1) :: Δk.map Fm.shift)
        (Syn.shift p1) (Syn.shift N1) (Syn.shift H1) (Syn.shift g1) (Syn.shift b1)
        (mul (Syn.shift p1) (Syn.shift N1) (Syn.shift N1) (Syn.shift N1) (Syn.shift A1)
          (conjUnipotent (Syn.shift p1) (Syn.shift N1) (Syn.shift P1) (Syn.shift L1)
            (Syn.shift m1) (Syn.shift t1) (var 0))) (Syn.shift c1) (Syn.shift e1)
      rw [hz1] at hrb
      have hcomb := zt_eq_trans hrb (zt_eq_trans hbv htv)
      simpa only [S1, z1, K, ZT.subst_ofNat, subst_eqb_local, subst_rem, PTm.subst_mul,
        subst_wordSize, subst_size, subst_pairT, subst_rightCosetTauParam, Syn.shift] using hcomb)
  exact zt_eq_trans (ZB3.rows_val (Γ := Δk) rightCosetB3 e1 S1 z1) hpc

/-- Weighted right-coset unipotent cancellation for `tauVec`:
if `L · A · P = triangular(D, X, T)` with `D ∈ GL_m(𝔽_p)` and `N = m + t` (`m, t ≥ 1`), then
`∑_{Y < size p m t} tauVec p N H g b (A · conjUnipotent(P, L, m, t, Y)) ≐ 0`. -/
theorem tauVec_weighted_right_coset_cancel {p N P L H g b m t A D X T : PTm n}
    (hf : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g)
    (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hD : Γ ⊢[PRAAx] isGL p m D)
    (hX : Γ ⊢[PRAAx] lt X (size p m t))
    (hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hconj : Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N m t D X T) :
    Γ ⊢[PRAAx] rationalVectorSum rightCosetTauBody (wordSize p N) (size p m t)
      (rightCosetTauParam p N P L H g b m t A) ≐ rationalZero (wordSize p N) := by
  let S := size p m t
  let M := wordSize p N
  let zp := rightCosetTauParam p N P L H g b m t A
  refine rationalVectorSum_eq_of_entries rightCosetTauBody M S zp (rationalZero M) ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hf, hg, hbc, hn, hm, ht, hA, hD, hX, hT, hconj]
    using [subst_rationalVectorSum, subst_rationalZero, subst_wordSize, subst_size,
           subst_rightCosetTauParam]
  let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
  let H' := Syn.shift H; let g' := Syn.shift g; let b' := Syn.shift b
  let m' := Syn.shift m; let t' := Syn.shift t; let A' := Syn.shift A
  let c : PTm (n + 1) := var 0
  let M' := Syn.subst (fun i => var i.succ) M; let S' := size p' m' t'
  let Δ := lt c M' :: Γ.map Fm.shift
  let zB3 := pairT (rightCosetTauParam p' N' P' L' H' g' b' m' t' A') c
  have hsum_rat : Δ ⊢[PRAAx]
      entry (rationalVectorSum rightCosetTauBody M' S' (rightCosetTauParam p' N' P' L' H' g' b' m' t' A')) c ≐
      ztToRat (sign (pred N') * rightCosetB3.cols.sum S' (pairT M' zB3)) := by
    refine rationalVectorSum_entry_eq_ztToRat_scaled rightCosetTauBody rightCosetB3.cols (sign (pred N')) hc ?_
    ipra_enter [_hY] with [hc] using [subst_entry, subst_inst2, subst_ztToRat, ZT.subst_mul,
      subst_sign, ZB.subst_val, subst_pairT, subst_rightCosetTauParam]
    have hM_s : Syn.subst (fun i => var i.succ) M' = wordSize (Syn.shift p') (Syn.shift N') := by
      simp only [M', M, p', N', subst_wordSize, Syn.shift]
    have hz_s : Syn.subst (fun i => var i.succ) zB3 =
        pairT (rightCosetTauParam (Syn.shift p') (Syn.shift N') (Syn.shift P') (Syn.shift L')
          (Syn.shift H') (Syn.shift g') (Syn.shift b') (Syn.shift m') (Syn.shift t') (Syn.shift A'))
          (Syn.shift c) := by
      simp only [zB3, subst_pairT, subst_rightCosetTauParam, Syn.shift]
    refine (entry_congr (rightCosetTauBody_at (Syn.shift p') (Syn.shift N') (Syn.shift P')
      (Syn.shift L') (Syn.shift H') (Syn.shift g') (Syn.shift b') (Syn.shift m')
      (Syn.shift t') (Syn.shift A') (var 0)) (.eqRefl (Syn.shift c))).eqTrans
      ((tauVec_at (Syn.shift p') (Syn.shift N') (Syn.shift H') (Syn.shift g') (Syn.shift b')
        (mul (Syn.shift p') (Syn.shift N') (Syn.shift N') (Syn.shift N') (Syn.shift A')
          (conjUnipotent (Syn.shift p') (Syn.shift N') (Syn.shift P') (Syn.shift L')
            (Syn.shift m') (Syn.shift t') (var 0))) (Syn.shift c) (hM_s ▸ hc)).eqTrans
      (ztToRat_congr ?_))
    rw [hM_s, hz_s]
    exact zt_mul_congr zt_eq_refl (rightCosetB3_col_eq (Syn.shift p') (Syn.shift N')
      (Syn.shift P') (Syn.shift L') (Syn.shift H') (Syn.shift g') (Syn.shift b')
      (Syn.shift m') (Syn.shift t') (Syn.shift A') (Syn.shift c) (var 0))
  have hcol0 : Δ ⊢[PRAAx] ZT.eq (rightCosetB3.cols.sum S' (pairT M' zB3)) (ZT.ofNat zero) := by
    apply ZT.derive
    rw [← ZB3.toZ_fubini (Γ := Δ) rightCosetB3 M' S' zB3]
    have hrows0 : Δ ⊢[PRAAx] ZT.eq (rightCosetB3.rows.sum M' (pairT S' zB3)) (ZT.ofNat zero) := by
      refine zt_sum_eq_zero_of_all_zero rightCosetB3.rows M' (pairT S' zB3) ?_
      ipra_enter [_he] with [hf, hg, hbc, hn, hm, ht, hA, hD, hX, hT, hconj]
        using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, subst_pairT]
      have hS_s : Syn.subst (fun i => var i.succ) S' = size (Syn.shift p') (Syn.shift m') (Syn.shift t') := by
        simp only [S', subst_size, Syn.shift]
      have hz_s : Syn.subst (fun i => var i.succ) zB3 =
          pairT (rightCosetTauParam (Syn.shift p') (Syn.shift N') (Syn.shift P') (Syn.shift L')
            (Syn.shift H') (Syn.shift g') (Syn.shift b') (Syn.shift m') (Syn.shift t') (Syn.shift A'))
            (Syn.shift c) := by
        simp only [zB3, subst_pairT, subst_rightCosetTauParam, Syn.shift]
      rw [hS_s, hz_s]
      exact rightCosetB3_row_zero hf hg hbc hn hm ht hA hD hX hT hconj
    exact ZT.toZ_eq hrows0
  have hzero : Δ ⊢[PRAAx] ZT.eq (sign (pred N') * rightCosetB3.cols.sum S' (pairT M' zB3)) (ZT.ofNat zero) :=
    zt_eq_trans (zt_mul_congr zt_eq_refl hcol0) (zt_eq_mul_zero_right (sign (pred N')))
  have hfin := hsum_rat.eqTrans
    ((ztToRat_congr hzero).eqTrans
      (ztToRat_zero.eqTrans (natCode_zero_eq_scalarZero.eqTrans (rational_zero_at M' c hc).eqSymm)))
  simpa only [S', S, zp, M', M, p', N', P', L', H', g', b', m', t', A', c,
    subst_size, subst_rightCosetTauParam, Syn.shift] using hfin

/-! ## Section 4 — Cyclic pairing readout, Frobenius-orbit orthogonality, and canonical `τ_b` -/

private theorem modSub_zero_modSub {k : ℕ} {Δ : List (Fm PTm k)} {M c u : PTm k}
    (hM : Δ ⊢[PRAAx] le one M) :
    Δ ⊢[PRAAx] modSub M zero (modSub M c u) ≐ modSub M u c := by
  have hMp := pos_of_one_le hM
  have h1 := rem_add_modSub hMp zero (modSub M c u)
  have h2 := rem_add_modSub hMp c u
  have h5 := modSub_lt hMp zero (modSub M c u)
  have h6 := modSub_lt hMp u c
  have hsum1 : Δ ⊢[PRAAx] rem (c + (modSub M c u + modSub M zero (modSub M c u))) M ≐
      rem (c + zero) M :=
    DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp (.eqRefl (rem c M)) h1
  have hsum2 : Δ ⊢[PRAAx] rem (c + (modSub M c u + modSub M u c)) M ≐ rem (c + zero) M := by
    have h_b : Δ ⊢[PRAAx] rem (c + modSub M u c) M ≐ rem u M := rem_add_modSub hMp u c
    have h_c : Δ ⊢[PRAAx] rem ((c + modSub M u c) + modSub M c u) M ≐ rem c M :=
      (DiophantineNumberTheory.ModularCertificate.rem_add_congr hMp h_b
        (.eqRefl (rem (modSub M c u) M))).eqTrans h2
    have hre : Δ ⊢[PRAAx] c + (modSub M c u + modSub M u c) ≐
        (c + modSub M u c) + modSub M c u := by ipra_ring
    exact (congrAp2 remF hre (.eqRefl M)).eqTrans
      (h_c.eqTrans (congrAp2 remF (add_zero c).eqSymm (.eqRefl M)))
  have heq_rem := rem_cancel_left hMp (rem_cancel_left hMp (hsum1.eqTrans hsum2.eqSymm))
  exact (Division.div_mod_of_lt hMp h5).andE₂.eqSymm.eqTrans
    (heq_rem.eqTrans (Division.div_mod_of_lt hMp h6).andE₂)

private theorem modSub_swap_eqb {k : ℕ} {Δ : List (Fm PTm k)} {M u v c : PTm k}
    (hM : Δ ⊢[PRAAx] le one M) (hc : Δ ⊢[PRAAx] lt c M) :
    Δ ⊢[PRAAx] eqb (rem v M) (modSub M (rem u M) c) ≐
      eqb (modSub M (rem u M) (rem v M)) c := by
  have hMp := pos_of_one_le hM
  have hms1 := modSub_lt hMp (rem u M) c
  have hms2 := modSub_lt hMp (rem u M) (rem v M)
  have hr1 := rem_add_modSub hMp (rem u M) c
  have hr2 := rem_add_modSub hMp (rem u M) (rem v M)
  have hv_lt := (div_mod_at hMp (x := v)).andE₂
  refine .orE (eqb_cases (rem v M) (modSub M (rem u M) c)) ?_ ?_
  · let Δ0 := (eqb (rem v M) (modSub M (rem u M) c) ≐ zero) :: Δ
    have hne_lhs : Δ0 ⊢[PRAAx] neg (rem v M ≐ modSub M (rem u M) c) := by
      refine .impI ?_
      exact Foundations.BoundedReflection.one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1)
    have hne_rhs : Δ0 ⊢[PRAAx] neg (modSub M (rem u M) (rem v M) ≐ c) := by
      refine .impI ?_
      let Δ0b := (modSub M (rem u M) (rem v M) ≐ c) :: Δ0
      have he1 : Δ0b ⊢[PRAAx] rem (c + rem v M) M ≐ rem (rem u M) M := by
        have hr2' : Δ0b ⊢[PRAAx] rem (rem v M + modSub M (rem u M) (rem v M)) M ≐ rem (rem u M) M :=
          hr2.wk.wk
        have hre : Δ0b ⊢[PRAAx] c + rem v M ≐ rem v M + modSub M (rem u M) (rem v M) :=
          (congrAdd Prf.hyp0.eqSymm (.eqRefl _)).eqTrans (add_comm _ _)
        exact (congrAp2 remF hre (.eqRefl M)).eqTrans hr2'
      have heq_rem := rem_cancel_left hMp.wk.wk (he1.eqTrans hr1.wk.wk.eqSymm)
      have heq_vm := (Division.div_mod_of_lt hMp.wk.wk hv_lt.wk.wk).andE₂.eqSymm.eqTrans
        (heq_rem.eqTrans (Division.div_mod_of_lt hMp.wk.wk hms1.wk.wk).andE₂)
      exact hne_lhs.wk.impE heq_vm
    exact Prf.hyp0.eqTrans (eqb_of_ne hne_rhs).eqSymm
  · let Δ1 := (eqb (rem v M) (modSub M (rem u M) c) ≐ one) :: Δ
    have heq_lhs : Δ1 ⊢[PRAAx] rem v M ≐ modSub M (rem u M) c := eq_of_eqb Prf.hyp0
    have he1 : Δ1 ⊢[PRAAx] rem (rem v M + c) M ≐ rem (rem u M) M :=
      (congrAp2 remF ((add_comm _ _).eqTrans (congrAdd (.eqRefl c) heq_lhs)) (.eqRefl M)).eqTrans hr1.wk
    have heq_rem := rem_cancel_left hMp.wk (he1.eqTrans hr2.wk.eqSymm)
    have heq_rhs := (Division.div_mod_of_lt hMp.wk hc.wk).andE₂.eqSymm.eqTrans
      (heq_rem.eqTrans (Division.div_mod_of_lt hMp.wk hms2.wk).andE₂)
    exact Prf.hyp0.eqTrans (eqb_of_eq heq_rhs.eqSymm).eqSymm

private theorem normalize_ofNat_eq_divide {k : ℕ} {Δ : List (Fm PTm k)} {S M : PTm k}
    (hM : Δ ⊢[PRAAx] le one M) :
    Δ ⊢[PRAAx] RationalIntegerNormalization.normalize (ZT.ofNat S) M ≐ divide (natCode S) (natCode M) := by
  have hM_nz : Δ ⊢[PRAAx] RationalPrimeValuation.nonzero (natCode M) :=
    natCode_nonzero_of_one_le hM
  have hwf := normalize_well_formed (ZT.ofNat S) M hM
  have hmul : Δ ⊢[PRAAx] multiply (natCode M) (RationalIntegerNormalization.normalize (ZT.ofNat S) M) ≐ natCode S := by
    refine RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (RationalArithmetic.multiply_guard (natCode M) (RationalIntegerNormalization.normalize (ZT.ofNat S) M))
      (natCode_well_formed S)
      (RationalArithmetic.multiply_value (natCode M) (RationalIntegerNormalization.normalize (ZT.ofNat S) M))
      (RationalSignedInteger.natCode_represents S)
      (RationalArithmetic.product_denominator_positive _ _)
      (le_refl one) ?_
    apply ZT.derive
    have eM := ZT.toZ_eq (RationalSignedInteger.natCode_represents (Γ := Δ) M)
    have eQ := ZT.toZ_eq (normalize_preserves_value (ZT.ofNat S) M hM)
    simp only [RationalArithmetic.productDenominator, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_mul, map_mul, Q.mk_one, map_one, mul_one] at eM eQ ⊢
    linear_combination ZT.toZ Δ (RationalSupMetric.numeratorOf (RationalIntegerNormalization.normalize (ZT.ofNat S) M)) * eM.symm +
      Groth.ι (Q.mk Δ (RationalSupMetric.denominatorOf (natCode M))) * eQ.symm
  have hdiv : Δ ⊢[PRAAx] divide (natCode S) (natCode M) ≐
      multiply (reciprocal (natCode M)) (multiply (natCode M) (RationalIntegerNormalization.normalize (ZT.ofNat S) M)) := by
    unfold divide
    exact (multiply_congr hmul.eqSymm (.eqRefl _)).eqTrans (multiply_commutative _ _)
  have hassoc := (multiply_associative (Γ := Δ) (reciprocal (natCode M)) (natCode M)
    (RationalIntegerNormalization.normalize (ZT.ofNat S) M)).eqSymm
  have hinv := multiply_reciprocal_left (natCode M) hM_nz
  exact (hdiv.eqTrans (hassoc.eqTrans
    ((multiply_congr hinv (.eqRefl _)).eqTrans
      ((multiply_one_left _).eqTrans (normalize_fixed_point _ hwf))))).eqSymm

private theorem ztToRat_eq_mul_natCode_normalize {k : ℕ} {Δ : List (Fm PTm k)}
    {M G S : PTm k} {z : ZT k}
    (hM : Δ ⊢[PRAAx] le one M)
    (heq : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat M * z) (ZT.ofNat (G * S))) :
    Δ ⊢[PRAAx] ztToRat z ≐ multiply (natCode G) (RationalIntegerNormalization.normalize (ZT.ofNat S) M) := by
  have hL := ztToRat_of_cleared_eq hM heq
  have hdiv_mul : Δ ⊢[PRAAx] divide (natCode (G * S)) (natCode M) ≐
      multiply (natCode G) (divide (natCode S) (natCode M)) := by
    unfold divide
    exact (multiply_congr (natCode_multiply G S).eqSymm (.eqRefl _)).eqTrans
      (multiply_associative (natCode G) (natCode S) (reciprocal (natCode M)))
  exact hL.eqTrans (hdiv_mul.eqTrans (multiply_congr (.eqRefl (natCode G)) (normalize_ofNat_eq_divide hM).eqSymm))

private theorem rem_pw_wordSize_eq_one {k : ℕ} {Δ : List (Fm PTm k)} {p m : PTm k}
    (hp : Δ ⊢[PRAAx] le two p) (hm : Δ ⊢[PRAAx] le one m)
    (hM2 : Δ ⊢[PRAAx] le two (wordSize p m)) :
    Δ ⊢[PRAAx] rem (pw p m) (wordSize p m) ≐ one := by
  let _ := hm
  have hM1 : Δ ⊢[PRAAx] le one (wordSize p m) := le_trans one_le_two hM2
  have hMp := pos_of_one_le hM1
  have hge1 : Δ ⊢[PRAAx] le one (pw p m) := by
    have hp1 : Δ ⊢[PRAAx] le one p := le_trans one_le_two hp
    have hpw_ge1 : ∀ r : PTm k, Δ ⊢[PRAAx] le one (pw p r) := by
      intro r
      ipra_induct r using [subst_le, subst_one_local, subst_pw_local]
      · exact le_congr (.eqRefl one) (pw_zero p).eqSymm (le_refl one)
      · ipra_step [ih] with [hp1] using [subst_le, subst_one_local, subst_pw_local]
        exact le_congr (.eqRefl one) (pw_succ (Syn.shift p) (var 0)).eqSymm (one_le_mul _ _ ih hp1)
    exact hpw_ge1 m
  have hpw_eq : Δ ⊢[PRAAx] pw p m ≐ one + wordSize p m * one := by
    have hpos := pos_of_one_le hge1
    have hws : Δ ⊢[PRAAx] wordSize p m ≐ pred (pw p m) :=
      (monus_succ (pw p m) zero).eqTrans (congrPred (monus_zero (pw p m)))
    have h1 : Δ ⊢[PRAAx] one + pred (pw p m) ≐ succ (pred (pw p m)) :=
      (add_comm one _).eqTrans ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))
    exact hpos.eqTrans (h1.eqSymm.eqTrans (congrAdd (.eqRefl one) (hws.eqSymm.eqTrans (mul_one_right _).eqSymm)))
  exact (congrAp2 remF hpw_eq (.eqRefl _)).eqTrans
    ((Division.rem_add_mul one (wordSize p m) one).eqTrans
      (Division.div_mod_of_lt hMp hM2).andE₂)

private theorem zt_sum_eq_ofNat_sum {k : ℕ} {Δ : List (Fm PTm k)} (f : PTm 2) (N x : PTm k) :
    Δ ⊢[PRAAx] ZT.eq ((⟨f, zero⟩ : ZB).sum N x) (ZT.ofNat (ap2 (sumF f) N x)) := by
  have hz : Δ ⊢[PRAAx] ap2 (sumF zero) N x ≐ zero :=
    sum_zero_of_bounded zero x N (by
      ipra_enter [_hi]
      ipra_eval)
  apply ZT.derive
  simp only [ZB.sum, ZT.toZ, ZT.ofNat, natEq hz, Q.mk_zero, map_zero, sub_zero]

/-- Packed parameter tuple for `tauVecBody`: `(p, m, H, g, b)`. -/
def tauVecParam (p m H g b : PTm n) : PTm n :=
  pairT (pairT p m) (pairT (pairT H g) b)

ipra_subst tauVecParam [subst_pairT]

/-- Summand body `A ↦ tauVec p m H g b A` for `cyclicPairingSum`. -/
def tauVecBody : PTm 2 :=
  let pm := fstT (var 1)
  let r := sndT (var 1)
  tauVec (fstT pm) (sndT pm) (fstT (fstT r)) (sndT (fstT r)) (sndT r) (var 0)

theorem tauVecBody_at (p m H g b A : PTm n) :
    Γ ⊢[PRAAx] inst2 tauVecBody A (tauVecParam p m H g b) ≐ tauVec p m H g b A := by
  let z := tauVecParam p m H g b
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hm : Γ ⊢[PRAAx] sndT (fstT z) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hH : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ H :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Γ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ g :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Γ ⊢[PRAAx] sndT (sndT z) ≐ b := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![A, z] tauVecBody ≐ _
  simp only [tauVecBody, subst_tauVec, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (tauVec (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp, hm, hH, hg, hb, .eqRefl A] using [subst_tauVec]

/-- Packed data for `pairCoordTermZB`: `(p, m, H, g, b, b', A, c)`. -/
private def pairProdData (p m H g b b' A c : PTm n) : PTm n :=
  pairT (pairT (pairT p m) (pairT H g)) (pairT (pairT b b') (pairT A c))

ipra_subst pairProdData [subst_pairT]

/-- Double-sum body `(e₁, e₂, pairProdData p m H g b b' A c) ↦ [b·e₁ - b'·e₂ ≡ c (mod M)] · A_{P_{e₁}}(A) · A_{P_{e₂}}(A)`. -/
private def pairCoordTermZB : ZB3 :=
  let w := var 2
  let l := fstT w; let r := sndT w
  let p := fstT (fstT l); let m := sndT (fstT l)
  let H := fstT (sndT l); let g := sndT (sndT l)
  let b := fstT (fstT r); let b' := sndT (fstT r)
  let A := fstT (sndT r); let c := sndT (sndT r)
  let M := wordSize p m
  let hit := eqb (modSub M (rem (b * var 0) M) (rem (b' * var 1) M)) c
  let p1 := primaryValue p m (expDegree p m H g (var 0)) (expLower p m H g (var 0)) A
  let p2 := primaryValue p m (expDegree p m H g (var 1)) (expLower p m H g (var 1)) A
  { pos := hit * (p1.pos * p2.pos + p1.neg * p2.neg),
    neg := hit * (p1.pos * p2.neg + p1.neg * p2.pos) }

private theorem pairCoordTermZB_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' A c e₁ e₂ : PTm k) :
    let M := wordSize p m
    Δ ⊢[PRAAx] ZT.eq (ZB3.val pairCoordTermZB e₁ e₂ (pairProdData p m H g b b' A c))
      (ZT.ofNat (eqb (modSub M (rem (b * e₁) M) (rem (b' * e₂) M)) c) *
        (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A *
         primaryValue p m (expDegree p m H g e₂) (expLower p m H g e₂) A)) := by
  intro M
  let w := pairProdData p m H g b b' A c
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT w)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT w)) ≐ m :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hH : Δ ⊢[PRAAx] fstT (sndT (fstT w)) ≐ H :=
    (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Δ ⊢[PRAAx] sndT (sndT (fstT w)) ≐ g :=
    (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Δ ⊢[PRAAx] fstT (fstT (sndT w)) ≐ b :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hb' : Δ ⊢[PRAAx] sndT (fstT (sndT w)) ≐ b' :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hA : Δ ⊢[PRAAx] fstT (sndT (sndT w)) ≐ A :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hc : Δ ⊢[PRAAx] sndT (sndT (sndT w)) ≐ c :=
    (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hM : Δ ⊢[PRAAx] wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) ≐ M := by
    ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp, hm] using [subst_wordSize]
  have hhit : Δ ⊢[PRAAx]
      eqb (modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))
        (rem (fstT (fstT (sndT w)) * e₁) (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))))
        (rem (sndT (fstT (sndT w)) * e₂) (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))))
        (sndT (sndT (sndT w))) ≐
      eqb (modSub M (rem (b * e₁) M) (rem (b' * e₂) M)) c := by
    ipra_congr (eqb (modSub (var 0) (rem (var 1 * var 4) (var 0)) (rem (var 2 * var 5) (var 0))) (var 3) : PTm 6)
      with [hM, hb, hb', hc, .eqRefl e₁, .eqRefl e₂] using [subst_eqb_local, subst_modSub, subst_rem]
  have hpv1 : Δ ⊢[PRAAx]
      ZT.eq (primaryValue (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
        (expDegree (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₁)
        (expLower (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₁)
        (fstT (sndT (sndT w))))
        (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A) := by
    have hpos := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 5))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 5)) (var 4)).pos : PTm 6)
        with [hp, hm, hH, hg, hA, .eqRefl e₁]
        using [subst_primaryValue, subst_expDegree, subst_expLower]
    have hneg := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 5))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 5)) (var 4)).neg : PTm 6)
        with [hp, hm, hH, hg, hA, .eqRefl e₁]
        using [subst_primaryValue, subst_expDegree, subst_expLower]
    apply ZT.derive; simp only [ZT.toZ, natEq hpos, natEq hneg]
  have hpv2 : Δ ⊢[PRAAx]
      ZT.eq (primaryValue (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
        (expDegree (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₂)
        (expLower (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₂)
        (fstT (sndT (sndT w))))
        (primaryValue p m (expDegree p m H g e₂) (expLower p m H g e₂) A) := by
    have hpos := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 5))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 5)) (var 4)).pos : PTm 6)
        with [hp, hm, hH, hg, hA, .eqRefl e₂]
        using [subst_primaryValue, subst_expDegree, subst_expLower]
    have hneg := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 5))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 5)) (var 4)).neg : PTm 6)
        with [hp, hm, hH, hg, hA, .eqRefl e₂]
        using [subst_primaryValue, subst_expDegree, subst_expLower]
    apply ZT.derive; simp only [ZT.toZ, natEq hpos, natEq hneg]
  have hp1_z := ZT.toZ_eq hpv1
  have hp2_z := ZT.toZ_eq hpv2
  apply ZT.derive
  let p1t := primaryValue (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
    (expDegree (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₁)
    (expLower (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₁)
    (fstT (sndT (sndT w)))
  let p2t := primaryValue (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
    (expDegree (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₂)
    (expLower (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) e₂)
    (fstT (sndT (sndT w)))
  have hfold1 : ZT.subst ![e₁, e₂, w]
      (primaryValue (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
        (expDegree (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
          (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2)))) (var 0))
        (expLower (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
          (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2)))) (var 0))
        (fstT (sndT (sndT (var 2))))) = p1t := by
    simp only [p1t, subst_primaryValue, subst_expDegree, subst_expLower,
      subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hfold2 : ZT.subst ![e₁, e₂, w]
      (primaryValue (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
        (expDegree (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
          (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2)))) (var 1))
        (expLower (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
          (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2)))) (var 1))
        (fstT (sndT (sndT (var 2))))) = p2t := by
    simp only [p2t, subst_primaryValue, subst_expDegree, subst_expLower,
      subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hp1p := congrArg ZT.pos hfold1
  have hp1n := congrArg ZT.neg hfold1
  have hp2p := congrArg ZT.pos hfold2
  have hp2n := congrArg ZT.neg hfold2
  change ZT.toZ Δ (ZT.mk (Syn.subst ![e₁, e₂, w] pairCoordTermZB.pos) (Syn.subst ![e₁, e₂, w] pairCoordTermZB.neg)) = _
  rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [pairCoordTermZB, PTm.subst_mul, PTm.subst_add, subst_eqb_local, subst_modSub,
    subst_rem, subst_wordSize, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ZT.toZ, Q.mk_mul, Q.mk_add, map_mul, map_add, natEq hhit]
  dsimp only [ZT.subst] at hp1p hp1n hp2p hp2n
  rw [hp1p, hp1n, hp2p, hp2n]
  have hp1_z' : ZT.toZ Δ p1t = ZT.toZ Δ (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A) := hp1_z
  have hp2_z' : ZT.toZ Δ p2t = ZT.toZ Δ (primaryValue p m (expDegree p m H g e₂) (expLower p m H g e₂) A) := hp2_z
  simp only [ZT.toZ] at hp1_z' hp2_z'
  rw [← hp1_z', ← hp2_z']
  ring

private def tauSignedZB : ZB :=
  let w := var 1
  let l := fstT w; let r := sndT w
  let s := tauSignedCoord (fstT l) (sndT l) (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r)) (sndT (sndT r)) (var 0)
  { pos := s.pos, neg := s.neg }

private def tauSignedConjZB : ZB :=
  let w := var 1
  let l := fstT w; let r := sndT w
  let p := fstT l; let m := sndT l
  let M := wordSize p m
  let s := tauSignedCoord p m (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r)) (sndT (sndT r))
    (modSub M zero (var 0))
  { pos := s.pos, neg := s.neg }

private def tauProdConjTermZB : ZB :=
  let w := var 1
  let l := fstT w; let r := sndT w
  let p := fstT (fstT l); let m := sndT (fstT l)
  let H := fstT (sndT l); let g := sndT (sndT l)
  let b := fstT (fstT r); let b' := sndT (fstT r)
  let A := fstT (sndT r); let c := sndT (sndT r)
  let M := wordSize p m
  let s1 := tauSignedCoord p m H g b A (var 0)
  let s2 := tauSignedCoord p m H g b' A (modSub M zero (modSub M c (var 0)))
  { pos := s1.pos * s2.pos + s1.neg * s2.neg,
    neg := s1.pos * s2.neg + s1.neg * s2.pos }

private def outerSwapB3 : ZB3 :=
  let ww := var 2; let ll := fstT ww; let rr := sndT ww
  let p1 := fstT (fstT ll); let m1 := sndT (fstT ll)
  let H1 := fstT (sndT ll); let g1 := sndT (sndT ll)
  let b1 := fstT (fstT rr); let b1' := sndT (fstT rr)
  let A1 := fstT (sndT rr); let c1 := sndT (sndT rr)
  let M1 := wordSize p1 m1
  let v1 := modSub M1 zero (modSub M1 c1 (var 0))
  let t1 := ZB.val tauCoordTermZB (var 1) (tauCoordData p1 m1 H1 g1 b1 A1 (var 0))
  let t2 := tauCoordTermZB.sum M1 (tauCoordData p1 m1 H1 g1 b1' A1 v1)
  { pos := t1.pos * t2.pos + t1.neg * t2.neg,
    neg := t1.pos * t2.neg + t1.neg * t2.pos }

private theorem outerSwapB3_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' A c u e₁ : PTm k) :
    let M := wordSize p m
    let v := modSub M zero (modSub M c u)
    Δ ⊢[PRAAx] ZT.eq (ZB3.val outerSwapB3 u e₁ (pairProdData p m H g b b' A c))
      (tauCoordTermZB.val e₁ (tauCoordData p m H g b A u) *
       tauCoordTermZB.sum M (tauCoordData p m H g b' A v)) := by
  intro M v
  let w := pairProdData p m H g b b' A c
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT w)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT w)) ≐ m :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hH : Δ ⊢[PRAAx] fstT (sndT (fstT w)) ≐ H :=
    (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Δ ⊢[PRAAx] sndT (sndT (fstT w)) ≐ g :=
    (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Δ ⊢[PRAAx] fstT (fstT (sndT w)) ≐ b :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hb' : Δ ⊢[PRAAx] sndT (fstT (sndT w)) ≐ b' :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hA : Δ ⊢[PRAAx] fstT (sndT (sndT w)) ≐ A :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hc : Δ ⊢[PRAAx] sndT (sndT (sndT w)) ≐ c :=
    (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hdat1 : Δ ⊢[PRAAx]
      tauCoordData (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w)))
        (sndT (sndT (fstT w))) (fstT (fstT (sndT w))) (fstT (sndT (sndT w))) u ≐
      tauCoordData p m H g b A u := by
    ipra_congr (tauCoordData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [hp, hm, hH, hg, hb, hA, .eqRefl u] using [subst_tauCoordData]
  have hM : Δ ⊢[PRAAx] wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) ≐ M := by
    ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp, hm] using [subst_wordSize]
  have hv : Δ ⊢[PRAAx]
      modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) zero
        (modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) (sndT (sndT (sndT w))) u) ≐ v := by
    ipra_congr (modSub (var 0) zero (modSub (var 0) (var 1) (var 2)) : PTm 3)
      with [hM, hc, .eqRefl u] using [subst_modSub]
  have hdat2 : Δ ⊢[PRAAx]
      tauCoordData (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w)))
        (sndT (sndT (fstT w))) (sndT (fstT (sndT w))) (fstT (sndT (sndT w)))
        (modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) zero
          (modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) (sndT (sndT (sndT w))) u)) ≐
      tauCoordData p m H g b' A v := by
    ipra_congr (tauCoordData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [hp, hm, hH, hg, hb', hA, hv] using [subst_tauCoordData]
  have h1p := congrInst2 tauCoordTermZB.pos (.eqRefl e₁) hdat1
  have h1n := congrInst2 tauCoordTermZB.neg (.eqRefl e₁) hdat1
  have h2p : Δ ⊢[PRAAx]
      ap2 (sumF tauCoordTermZB.pos) (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) _ ≐
      ap2 (sumF tauCoordTermZB.pos) M (tauCoordData p m H g b' A v) :=
    congrAp2 (sumF tauCoordTermZB.pos) hM hdat2
  have h2n : Δ ⊢[PRAAx]
      ap2 (sumF tauCoordTermZB.neg) (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) _ ≐
      ap2 (sumF tauCoordTermZB.neg) M (tauCoordData p m H g b' A v) :=
    congrAp2 (sumF tauCoordTermZB.neg) hM hdat2
  apply ZT.derive
  let t1l := tauCoordTermZB.val e₁ (tauCoordData (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
    (fstT (sndT (fstT w))) (sndT (sndT (fstT w))) (fstT (fstT (sndT w))) (fstT (sndT (sndT w))) u)
  let t2l := tauCoordTermZB.sum (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))
    (tauCoordData (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) (fstT (sndT (fstT w)))
      (sndT (sndT (fstT w))) (sndT (fstT (sndT w))) (fstT (sndT (sndT w)))
      (modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) zero
        (modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))) (sndT (sndT (sndT w))) u)))
  have h1z : ZT.toZ Δ t1l = ZT.toZ Δ (tauCoordTermZB.val e₁ (tauCoordData p m H g b A u)) := by
    simp only [t1l, ZB.val, ZT.toZ, natEq h1p, natEq h1n]
  have h2z : ZT.toZ Δ t2l = ZT.toZ Δ (tauCoordTermZB.sum M (tauCoordData p m H g b' A v)) := by
    simp only [t2l, ZB.sum, ZT.toZ, natEq h2p, natEq h2n]
  have hfold : ZT.toZ Δ (ZT.mk (Syn.subst ![u, e₁, w] outerSwapB3.pos) (Syn.subst ![u, e₁, w] outerSwapB3.neg)) =
      ZT.toZ Δ (t1l * t2l) := by
    have hf1 : ZT.subst ![u, e₁, w]
        (ZB.val tauCoordTermZB (var 1)
          (tauCoordData (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
            (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2))))
            (fstT (fstT (sndT (var 2)))) (fstT (sndT (sndT (var 2)))) (var 0))) = t1l := by
      simp only [t1l, ZB.subst_val, subst_tauCoordData, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    have hf2 : ZT.subst ![u, e₁, w]
        (tauCoordTermZB.sum (wordSize (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2)))))
          (tauCoordData (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
            (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2))))
            (sndT (fstT (sndT (var 2)))) (fstT (sndT (sndT (var 2))))
            (modSub (wordSize (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))) zero
              (modSub (wordSize (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2)))))
                (sndT (sndT (sndT (var 2)))) (var 0))))) = t2l := by
      simp only [t2l, ZB.subst_sum, subst_tauCoordData, subst_modSub, subst_wordSize,
        PTm.subst_zero, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1p' := congrArg ZT.pos hf1
    have h1n' := congrArg ZT.neg hf1
    have h2p' := congrArg ZT.pos hf2
    have h2n' := congrArg ZT.neg hf2
    dsimp only [ZT.subst] at h1p' h1n' h2p' h2n'
    rw [ZT.toZ_mul]
    simp only [outerSwapB3, PTm.subst_mul, PTm.subst_add, ZT.toZ]
    rw [h1p', h1n', h2p', h2n']
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    ring
  change ZT.toZ Δ (ZT.mk (Syn.subst ![u, e₁, w] outerSwapB3.pos) (Syn.subst ![u, e₁, w] outerSwapB3.neg)) = _
  rw [hfold, ZT.toZ_mul, h1z, h2z, ZT.toZ_mul]

private theorem outerSwapB3_row_eq {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' A c u : PTm k) :
    let M := wordSize p m
    let w := pairProdData p m H g b b' A c
    let v := modSub M zero (modSub M c u)
    ZT.toZ Δ (outerSwapB3.rows.val u (pairT M w)) =
      ZT.toZ Δ (tauSignedCoord p m H g b A u * tauSignedCoord p m H g b' A v) := by
  intro M w v
  let s1 := tauCoordTermZB.sum M (tauCoordData p m H g b A u)
  let s2 := tauCoordTermZB.sum M (tauCoordData p m H g b' A v)
  have hsc : ZT.toZ Δ (outerSwapB3.rowBody.sum M (pairT u w)) =
      ZT.toZ Δ s2 * ZT.toZ Δ s1 := by
    refine ZB.toZ_sum_scale outerSwapB3.rowBody tauCoordTermZB s2 M (pairT u w)
      (tauCoordData p m H g b A u) ?_
    ipra_enter [_he₁] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
    let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
    let Δe := lt (var 0) (sh M) :: Δ.map Fm.shift
    have hrb : Δe ⊢[PRAAx] ZT.eq
        (outerSwapB3.rowBody.val (var 0) (pairT (sh u) (sh w)))
        (outerSwapB3.val (sh u) (var 0) (sh w)) :=
      ZB3.rowBody_val (Γ := Δe) outerSwapB3 (sh u) (var 0) (sh w)
    have hbv := outerSwapB3_val (Δ := Δe)
      (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) (sh u) (var 0)
    have hw_s : sh w = pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) :=
      subst_pairProdData (fun i => var i.succ) p m H g b b' A c
    apply ZT.derive
    rw [ZT.toZ_eq hrb, hw_s, ZT.toZ_eq hbv, ZT.toZ_mul, ZT.toZ_mul]
    simp only [s2, M, v, sh, ZB.subst_sum, subst_tauCoordData, subst_modSub, subst_wordSize, PTm.subst_zero]
    ring
  have hsq : ZT.toZ Δ (sign (pred m)) * ZT.toZ Δ (sign (pred m)) = 1 := by
    have := ZT.toZ_eq (sign_square (Γ := Δ) (pred m))
    rw [ZT.toZ_mul, ZT.toZ_ofNat] at this
    simpa [one] using this
  rw [ZT.toZ_eq (ZB3.rows_val (Γ := Δ) outerSwapB3 u M w), hsc]
  simp only [tauSignedCoord, ZT.toZ_mul]
  calc
    ZT.toZ Δ s2 * ZT.toZ Δ s1
        = 1 * (ZT.toZ Δ s1 * ZT.toZ Δ s2) := by ring
    _ = (ZT.toZ Δ (sign (pred m)) * ZT.toZ Δ (sign (pred m))) *
          (ZT.toZ Δ s1 * ZT.toZ Δ s2) := by rw [hsq]
    _ = (ZT.toZ Δ (sign (pred m)) * ZT.toZ Δ s1) *
          (ZT.toZ Δ (sign (pred m)) * ZT.toZ Δ s2) := by ring

private theorem outerSwapB3_col_eq {k : ℕ} {Δ : List (Fm PTm k)}
    {p m H g b b' A c e₁ : PTm k}
    (hM : Δ ⊢[PRAAx] le one (wordSize p m)) (hc : Δ ⊢[PRAAx] lt c (wordSize p m)) :
    let M := wordSize p m
    let w := pairProdData p m H g b b' A c
    Δ ⊢[PRAAx] ZT.eq (outerSwapB3.cols.val e₁ (pairT M w))
      (pairCoordTermZB.rows.val e₁ (pairT M w)) := by
  intro M w
  have hMp := pos_of_one_le hM
  let u0 := rem (b * e₁) M
  have hu0_lt : Δ ⊢[PRAAx] lt u0 M := rem_lt_local hMp
  have hsingle : Δ ⊢[PRAAx] ZT.eq (outerSwapB3.colBody.sum M (pairT e₁ w))
      (outerSwapB3.colBody.val u0 (pairT e₁ w)) := by
    refine zt_sum_eq_single hu0_lt ?_
    ipra_enter [_hu] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat]
    refine .impI ?_
    let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
    let Δu := neg (var 0 ≐ sh u0) :: lt (var 0) (sh M) :: Δ.map Fm.shift
    have hcb : Δu ⊢[PRAAx] ZT.eq
        (outerSwapB3.colBody.val (var 0) (pairT (sh e₁) (sh w)))
        (outerSwapB3.val (var 0) (sh e₁) (sh w)) :=
      ZB3.colBody_val (Γ := Δu) outerSwapB3 (var 0) (sh e₁) (sh w)
    have hbv := outerSwapB3_val (Δ := Δu)
      (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) (var 0) (sh e₁)
    have htv := tauCoordTermZB_val (Γ := Δu)
      (sh p) (sh m) (sh H) (sh g) (sh b) (sh A) (var 0) (sh e₁)
    have hne : Δu ⊢[PRAAx] neg (rem (sh b * sh e₁) (wordSize (sh p) (sh m)) ≐ var 0) := by
      refine .impI ?_
      have heq_u0 : sh u0 = rem (sh b * sh e₁) (wordSize (sh p) (sh m)) := by
        simp only [sh, u0, M, subst_rem, PTm.subst_mul, subst_wordSize]
      exact Prf.hyp1.impE (Prf.hyp0.eqSymm.eqTrans (heq_u0 ▸ .eqRefl _))
    have hw_s : sh w = pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) :=
      subst_pairProdData (fun i => var i.succ) p m H g b b' A c
    apply ZT.derive
    change ZT.toZ Δu (outerSwapB3.colBody.val (var 0) (pairT (sh e₁) (sh w))) = ZT.toZ Δu (ZT.ofNat zero)
    rw [ZT.toZ_eq hcb, hw_s, ZT.toZ_eq hbv, ZT.toZ_mul, ZT.toZ_eq htv, ZT.toZ_mul,
      ZT.toZ_ofNat, natEq (eqb_of_ne hne), Q.mk_zero, map_zero, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ring
  let v0 := modSub M zero (modSub M c u0)
  have hv0_eq : Δ ⊢[PRAAx] v0 ≐ modSub M u0 c := modSub_zero_modSub hM
  have hmatch : ZT.toZ Δ (outerSwapB3.colBody.val u0 (pairT e₁ w)) =
      ZT.toZ Δ (pairCoordTermZB.rows.val e₁ (pairT M w)) := by
    rw [ZT.toZ_eq (ZB3.colBody_val (Γ := Δ) outerSwapB3 u0 e₁ w),
      ZT.toZ_eq (outerSwapB3_val (Δ := Δ) p m H g b b' A c u0 e₁),
      ZT.toZ_eq (ZB3.rows_val (Γ := Δ) pairCoordTermZB e₁ M w)]
    have htv1 := tauCoordTermZB_val (Γ := Δ) p m H g b A u0 e₁
    have hhit1 : Δ ⊢[PRAAx] eqb (rem (b * e₁) M) u0 ≐ one := eqb_of_eq (.eqRefl u0)
    have h1z : ZT.toZ Δ (tauCoordTermZB.val e₁ (tauCoordData p m H g b A u0)) =
        ZT.toZ Δ (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A) := by
      rw [ZT.toZ_eq htv1, ZT.toZ_mul, ZT.toZ_ofNat, natEq hhit1]
      simp [one]
    rw [ZT.toZ_mul, h1z]
    have hsc : ZT.toZ Δ (pairCoordTermZB.rowBody.sum M (pairT e₁ w)) =
        ZT.toZ Δ (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A) *
          ZT.toZ Δ (tauCoordTermZB.sum M (tauCoordData p m H g b' A v0)) := by
      refine ZB.toZ_sum_scale pairCoordTermZB.rowBody tauCoordTermZB
        (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A) M (pairT e₁ w)
        (tauCoordData p m H g b' A v0) ?_
      ipra_enter [_he₂] with [hM, hc, hv0_eq] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
      let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
      let Δ2 := lt (var 0) (sh M) :: Δ.map Fm.shift
      have hrb : Δ2 ⊢[PRAAx] ZT.eq
          (pairCoordTermZB.rowBody.val (var 0) (pairT (sh e₁) (sh w)))
          (pairCoordTermZB.val (sh e₁) (var 0) (sh w)) :=
        ZB3.rowBody_val (Γ := Δ2) pairCoordTermZB (sh e₁) (var 0) (sh w)
      have hbv := pairCoordTermZB_val (Δ := Δ2) (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) (sh e₁) (var 0)
      have htv2 := tauCoordTermZB_val (Γ := Δ2) (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (sh v0) (var 0)
      have hw_s : sh w = pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) :=
        subst_pairProdData (fun i => var i.succ) p m H g b b' A c
      have hsw := modSub_swap_eqb (Δ := Δ2) (M := wordSize (sh p) (sh m))
        (u := sh b * sh e₁) (v := sh b' * var 0) (c := sh c) hM hc
      have heqb_eq : Δ2 ⊢[PRAAx]
          eqb (modSub (wordSize (sh p) (sh m))
            (rem (sh b * sh e₁) (wordSize (sh p) (sh m)))
            (rem (sh b' * var 0) (wordSize (sh p) (sh m)))) (sh c) ≐
          eqb (rem (sh b' * var 0) (wordSize (sh p) (sh m))) (sh v0) := by
        have hv_eq' : Δ2 ⊢[PRAAx] sh v0 ≐
            modSub (wordSize (sh p) (sh m))
              (rem (sh b * sh e₁) (wordSize (sh p) (sh m))) (sh c) := by
          have : modSub (sh M) (sh u0) (sh c) = modSub (wordSize (sh p) (sh m))
              (rem (sh b * sh e₁) (wordSize (sh p) (sh m))) (sh c) := by
            simp only [sh, u0, M, subst_rem, PTm.subst_mul, subst_wordSize]
          exact this ▸ hv0_eq
        exact hsw.eqSymm.eqTrans (congrEqb (.eqRefl _) hv_eq'.eqSymm)
      apply ZT.derive
      rw [ZT.toZ_eq hrb, hw_s, ZT.toZ_eq hbv, ZT.toZ_mul, ZT.toZ_mul]
      change _ = ZT.toZ Δ2
        (primaryValue (sh p) (sh m) (expDegree (sh p) (sh m) (sh H) (sh g) (sh e₁))
          (expLower (sh p) (sh m) (sh H) (sh g) (sh e₁)) (sh A) *
         tauCoordTermZB.val (var 0) (tauCoordData (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (sh v0)))
      rw [ZT.toZ_mul, ZT.toZ_eq htv2, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq heqb_eq]
      ring
    exact hsc.symm
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.cols_val (Γ := Δ) outerSwapB3 e₁ M w), ZT.toZ_eq hsingle, hmatch]

/-- Coordinate `c < M` of `tauVec(b, A) * conj(tauVec(b', A))` equals the signed double sum
`∑_{e₁ < M} ∑_{e₂ < M} [b·e₁ - b'·e₂ ≡ c (mod M)] · A_{P_{e₁}}(A) · A_{P_{e₂}}(A)`. -/
theorem tauVec_prod_conjugate_at {p m H g b b' A c : PTm n}
    (hc : Γ ⊢[PRAAx] lt c (wordSize p m)) :
    let M := wordSize p m
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor M) M
        (tauVec p m H g b A) (cyclicConjugate M (tauVec p m H g b' A))) c ≐
      ztToRat (pairCoordTermZB.rows.sum M (pairT M (pairProdData p m H g b b' A c))) := by
  intro M
  have hM1 : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ c) hc
  have hMp := pos_of_one_le hM1
  let w := pairProdData p m H g b b' A c
  let sData (bb : PTm n) := pairT (pairT p m) (pairT (pairT H g) (pairT bb A))
  have htauS_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p1 m1 H1 g1 b1 A1 u1 : PTm k),
      Δ ⊢[PRAAx] ZT.eq (tauSignedZB.val u1 (pairT (pairT p1 m1) (pairT (pairT H1 g1) (pairT b1 A1))))
        (tauSignedCoord p1 m1 H1 g1 b1 A1 u1) := by
    intro k Δ p1 m1 H1 g1 b1 A1 u1
    let z := pairT (pairT p1 m1) (pairT (pairT H1 g1) (pairT b1 A1))
    have hp1 : Δ ⊢[PRAAx] fstT (fstT z) ≐ p1 := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
    have hm1 : Δ ⊢[PRAAx] sndT (fstT z) ≐ m1 := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
    have hH1 : Δ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ H1 :=
      (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    have hg1 : Δ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ g1 :=
      (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
    have hb1 : Δ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ b1 :=
      (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
    have hA1 : Δ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ A1 :=
      (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
    have hpos := by
      ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)).pos : PTm 7)
        with [hp1, hm1, hH1, hg1, hb1, hA1, .eqRefl u1] using [subst_tauSignedCoord]
    have hneg := by
      ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)).neg : PTm 7)
        with [hp1, hm1, hH1, hg1, hb1, hA1, .eqRefl u1] using [subst_tauSignedCoord]
    have hfold : ZT.subst ![u1, z]
        (tauSignedCoord (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)) =
        tauSignedCoord (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z)))
          (sndT (fstT (sndT z))) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) u1 := by
      simp only [subst_tauSignedCoord, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    apply ZT.derive
    have heq : tauSignedZB.val u1 z = ZT.subst ![u1, z]
        (tauSignedCoord (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)) := rfl
    rw [heq, hfold]
    simp only [ZT.toZ, natEq hpos, natEq hneg]
  have htauC_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p1 m1 H1 g1 b1 A1 u1 : PTm k),
      Δ ⊢[PRAAx] ZT.eq (tauSignedConjZB.val u1 (pairT (pairT p1 m1) (pairT (pairT H1 g1) (pairT b1 A1))))
        (tauSignedCoord p1 m1 H1 g1 b1 A1 (modSub (wordSize p1 m1) zero u1)) := by
    intro k Δ p1 m1 H1 g1 b1 A1 u1
    let z := pairT (pairT p1 m1) (pairT (pairT H1 g1) (pairT b1 A1))
    have hp1 : Δ ⊢[PRAAx] fstT (fstT z) ≐ p1 := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
    have hm1 : Δ ⊢[PRAAx] sndT (fstT z) ≐ m1 := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
    have hH1 : Δ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ H1 :=
      (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    have hg1 : Δ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ g1 :=
      (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
    have hb1 : Δ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ b1 :=
      (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
    have hA1 : Δ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ A1 :=
      (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
    have hpos := by
      ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (modSub (wordSize (var 0) (var 1)) zero (var 6))).pos : PTm 7)
        with [hp1, hm1, hH1, hg1, hb1, hA1, .eqRefl u1]
        using [subst_tauSignedCoord, subst_modSub, subst_wordSize]
    have hneg := by
      ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (modSub (wordSize (var 0) (var 1)) zero (var 6))).neg : PTm 7)
        with [hp1, hm1, hH1, hg1, hb1, hA1, .eqRefl u1]
        using [subst_tauSignedCoord, subst_modSub, subst_wordSize]
    have hfold : ZT.subst ![u1, z]
        (tauSignedCoord (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
          (modSub (wordSize (fstT (fstT (var 1))) (sndT (fstT (var 1)))) zero (var 0))) =
        tauSignedCoord (fstT (fstT z)) (sndT (fstT z)) (fstT (fstT (sndT z)))
          (sndT (fstT (sndT z))) (fstT (sndT (sndT z))) (sndT (sndT (sndT z)))
          (modSub (wordSize (fstT (fstT z)) (sndT (fstT z))) zero u1) := by
      simp only [subst_tauSignedCoord, subst_modSub, subst_wordSize, PTm.subst_zero,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply ZT.derive
    have heq : tauSignedConjZB.val u1 z = ZT.subst ![u1, z]
        (tauSignedCoord (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
          (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
          (modSub (wordSize (fstT (fstT (var 1))) (sndT (fstT (var 1)))) zero (var 0))) := rfl
    rw [heq, hfold]
    simp only [ZT.toZ, natEq hpos, natEq hneg]
  have hprod_val : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p1 m1 H1 g1 b1 b1' A1 c1 u1 : PTm k),
      Δ ⊢[PRAAx] ZT.eq (tauProdConjTermZB.val u1 (pairProdData p1 m1 H1 g1 b1 b1' A1 c1))
        (tauSignedCoord p1 m1 H1 g1 b1 A1 u1 *
         tauSignedCoord p1 m1 H1 g1 b1' A1 (modSub (wordSize p1 m1) zero (modSub (wordSize p1 m1) c1 u1))) := by
    intro k Δ p1 m1 H1 g1 b1 b1' A1 c1 u1
    let z := pairProdData p1 m1 H1 g1 b1 b1' A1 c1
    have hp1 : Δ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p1 :=
      (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    have hm1 : Δ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ m1 :=
      (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
    have hH1 : Δ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ H1 :=
      (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
    have hg1 : Δ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ g1 :=
      (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
    have hb1 : Δ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ b1 :=
      (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    have hb1' : Δ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ b1' :=
      (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
    have hA1 : Δ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ A1 :=
      (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
    have hc1 : Δ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ c1 :=
      (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
    let s1l := tauSignedCoord (fstT (fstT (fstT z))) (sndT (fstT (fstT z))) (fstT (sndT (fstT z)))
      (sndT (sndT (fstT z))) (fstT (fstT (sndT z))) (fstT (sndT (sndT z))) u1
    let s2l := tauSignedCoord (fstT (fstT (fstT z))) (sndT (fstT (fstT z))) (fstT (sndT (fstT z)))
      (sndT (sndT (fstT z))) (sndT (fstT (sndT z))) (fstT (sndT (sndT z)))
      (modSub (wordSize (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))) zero
        (modSub (wordSize (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))) (sndT (sndT (sndT z))) u1))
    have hs1 : Δ ⊢[PRAAx] ZT.eq s1l (tauSignedCoord p1 m1 H1 g1 b1 A1 u1) := by
      have hp := by
        ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)).pos : PTm 7)
          with [hp1, hm1, hH1, hg1, hb1, hA1, .eqRefl u1] using [subst_tauSignedCoord]
      have hn := by
        ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)).neg : PTm 7)
          with [hp1, hm1, hH1, hg1, hb1, hA1, .eqRefl u1] using [subst_tauSignedCoord]
      apply ZT.derive; simp only [s1l, ZT.toZ, natEq hp, natEq hn]
    have hs2 : Δ ⊢[PRAAx] ZT.eq s2l
        (tauSignedCoord p1 m1 H1 g1 b1' A1 (modSub (wordSize p1 m1) zero (modSub (wordSize p1 m1) c1 u1))) := by
      have hp := by
        ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
          (modSub (wordSize (var 0) (var 1)) zero (modSub (wordSize (var 0) (var 1)) (var 6) (var 7)))).pos : PTm 8)
          with [hp1, hm1, hH1, hg1, hb1', hA1, hc1, .eqRefl u1]
          using [subst_tauSignedCoord, subst_modSub, subst_wordSize]
      have hn := by
        ipra_congr ((tauSignedCoord (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
          (modSub (wordSize (var 0) (var 1)) zero (modSub (wordSize (var 0) (var 1)) (var 6) (var 7)))).neg : PTm 8)
          with [hp1, hm1, hH1, hg1, hb1', hA1, hc1, .eqRefl u1]
          using [subst_tauSignedCoord, subst_modSub, subst_wordSize]
      apply ZT.derive; simp only [s2l, ZT.toZ, natEq hp, natEq hn]
    have hfold : ZT.toZ Δ (tauProdConjTermZB.val u1 z) = ZT.toZ Δ (s1l * s2l) := by
      have hf1 : ZT.subst ![u1, z]
          (tauSignedCoord (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (fstT (sndT (fstT (var 1))))
            (sndT (sndT (fstT (var 1)))) (fstT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (var 0)) = s1l := by
        simp only [s1l, subst_tauSignedCoord, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      have hf2 : ZT.subst ![u1, z]
          (tauSignedCoord (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (fstT (sndT (fstT (var 1))))
            (sndT (sndT (fstT (var 1)))) (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1))))
            (modSub (wordSize (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))) zero
              (modSub (wordSize (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))))
                (sndT (sndT (sndT (var 1)))) (var 0)))) = s2l := by
        simp only [s2l, subst_tauSignedCoord, subst_modSub, subst_wordSize, PTm.subst_zero,
          subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hf1p := congrArg ZT.pos hf1
      have hf1n := congrArg ZT.neg hf1
      have hf2p := congrArg ZT.pos hf2
      have hf2n := congrArg ZT.neg hf2
      dsimp only [ZT.subst] at hf1p hf1n hf2p hf2n
      have heq : tauProdConjTermZB.val u1 z =
          ZT.mk (Syn.subst ![u1, z] tauProdConjTermZB.pos) (Syn.subst ![u1, z] tauProdConjTermZB.neg) := rfl
      rw [heq, ZT.toZ_mul]
      simp only [tauProdConjTermZB, PTm.subst_mul, PTm.subst_add, ZT.toZ]
      rw [hf1p, hf1n, hf2p, hf2n]
      simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
      ring
    apply ZT.derive
    rw [hfold, ZT.toZ_mul, ZT.toZ_eq hs1, ZT.toZ_eq hs2, ZT.toZ_mul]
  let sh (t : PTm n) : PTm (n + 1) := Syn.subst (fun i => var i.succ) t
  have hrep1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      represents (entry (Syn.shift (tauVec p m H g b A)) (var 0))
        (tauSignedZB.val (var 0) (Syn.shift (sData b))) (Syn.shift one)) := by
    ipra_enter [hu] using [subst_represents, subst_entry, subst_tauVec, ZB.subst_val,
      subst_pairT, subst_wordSize]
    have hu_w : lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
        lt (var 0) (wordSize (sh p) (sh m)) := by
      simpa only [sh, M, subst_wordSize] using hu
    have hr := tauVec_represents (sh p) (sh m) (sh H) (sh g) (sh b) (sh A) (var 0) hu_w
    have hv := htauS_val (Δ := lt (var 0) (sh M) :: Γ.map Fm.shift)
      (sh p) (sh m) (sh H) (sh g) (sh b) (sh A) (var 0)
    have hvs : sh (sData b) =
        pairT (pairT (sh p) (sh m)) (pairT (pairT (sh H) (sh g)) (pairT (sh b) (sh A))) := by
      simp only [sh, sData, subst_pairT]
    change lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
      represents (entry (tauVec (sh p) (sh m) (sh H) (sh g) (sh b) (sh A)) (var 0))
        (tauSignedZB.val (var 0) (sh (sData b))) one
    rw [hvs]
    unfold represents
    apply ZT.derive
    have hr_z := ZT.toZ_eq hr
    have hv_z := ZT.toZ_eq hv
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at hr_z ⊢
    rw [hv_z]; exact hr_z
  have hrep2 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      represents (entry (Syn.shift (cyclicConjugate M (tauVec p m H g b' A))) (var 0))
        (tauSignedConjZB.val (var 0) (Syn.shift (sData b'))) (Syn.shift one)) := by
    ipra_enter [hu] with [hMp] using [subst_represents, subst_entry, subst_cyclicConjugate,
      subst_tauVec, ZB.subst_val, subst_pairT, subst_wordSize]
    have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
    have hmu_lt : lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
        lt (modSub (sh M) zero (var 0)) (sh M) :=
      modSub_lt hMp zero (var 0)
    have hmu_lt' : lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
        lt (modSub (sh M) zero (var 0)) (wordSize (sh p) (sh m)) :=
      lt_congr (.eqRefl _) (by rw [hM_s]; exact .eqRefl _) hmu_lt
    have hc_at := cyclic_conjugate_at (sh M)
      (tauVec (sh p) (sh m) (sh H) (sh g) (sh b') (sh A)) (var 0) hu
    have htv := tauVec_at (sh p) (sh m) (sh H) (sh g) (sh b') (sh A)
      (modSub (sh M) zero (var 0)) hmu_lt'
    have hwf := ztToRat_wellFormed (Γ := lt (var 0) (sh M) :: Γ.map Fm.shift)
      (tauSignedCoord (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (modSub (sh M) zero (var 0)))
    have hent := hc_at.eqTrans
      ((recode_eq_of_rationalEq (rationalEq_of_eq htv)).eqTrans (normalize_fixed_point _ hwf))
    have hrepr := normalize_preserves_value (Γ := lt (var 0) (sh M) :: Γ.map Fm.shift)
      (tauSignedCoord (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (modSub (sh M) zero (var 0)))
      one (le_refl one)
    have heq1 := hent.eqTrans (normalize_one _).eqSymm
    have hvs : sh (sData b') =
        pairT (pairT (sh p) (sh m)) (pairT (pairT (sh H) (sh g)) (pairT (sh b') (sh A))) := by
      simp only [sh, sData, subst_pairT]
    have hv := htauC_val (Δ := lt (var 0) (sh M) :: Γ.map Fm.shift)
      (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (var 0)
    have hrec_eq : lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
        represents (entry (cyclicConjugate (sh M)
          (tauVec (sh p) (sh m) (sh H) (sh g) (sh b') (sh A))) (var 0))
          (tauSignedCoord (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (modSub (sh M) zero (var 0))) one := by
      ipra_rw [heq1] using [subst_represents]
      exact hrepr
    change lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
      represents (entry (cyclicConjugate (sh M)
        (tauVec (sh p) (sh m) (sh H) (sh g) (sh b') (sh A))) (var 0))
        (tauSignedConjZB.val (var 0) (sh (sData b'))) one
    rw [hvs]
    unfold represents
    apply ZT.derive
    have hr_z := ZT.toZ_eq hrec_eq
    have hv_z := ZT.toZ_eq hv
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at hr_z ⊢
    rw [hv_z, hM_s.symm]; exact hr_z
  have hprod := cyclic_product_represented tauSignedZB tauSignedConjZB tauProdConjTermZB
    (m := M) (X := tauVec p m H g b A) (Y := cyclicConjugate M (tauVec p m H g b' A))
    (x := sData b) (y := sData b') (z := w) (D₁ := one) (D₂ := one) (c := c)
    (le_refl one) (le_refl one) hc hrep1 hrep2 (by
      ipra_enter [_hu] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_modSub]
      have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
      have h1 := hprod_val (Δ := lt (var 0) (sh M) :: Γ.map Fm.shift)
        (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) (var 0)
      have h2 := htauS_val (Δ := lt (var 0) (sh M) :: Γ.map Fm.shift)
        (sh p) (sh m) (sh H) (sh g) (sh b) (sh A) (var 0)
      have h3 := htauC_val (Δ := lt (var 0) (sh M) :: Γ.map Fm.shift)
        (sh p) (sh m) (sh H) (sh g) (sh b') (sh A) (modSub (sh M) (sh c) (var 0))
      have hw_s : sh w = pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) :=
        subst_pairProdData (fun i => var i.succ) p m H g b b' A c
      have hs1_s : sh (sData b) =
          pairT (pairT (sh p) (sh m)) (pairT (pairT (sh H) (sh g)) (pairT (sh b) (sh A))) := by
        simp only [sh, sData, subst_pairT]
      have hs2_s : sh (sData b') =
          pairT (pairT (sh p) (sh m)) (pairT (pairT (sh H) (sh g)) (pairT (sh b') (sh A))) := by
        simp only [sh, sData, subst_pairT]
      change lt (var 0) (sh M) :: Γ.map Fm.shift ⊢[PRAAx]
        ZT.eq (tauProdConjTermZB.val (var 0) (sh w))
          (tauSignedZB.val (var 0) (sh (sData b)) *
           tauSignedConjZB.val (modSub (sh M) (sh c) (var 0)) (sh (sData b')))
      rw [hw_s, hs1_s, hs2_s]
      apply ZT.derive
      rw [ZT.toZ_eq h1, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq h2, ZT.toZ_eq h3, hM_s])
  have hnorm_eq : Γ ⊢[PRAAx] RationalIntegerNormalization.normalize (tauProdConjTermZB.sum M w) (one * one) ≐
      ztToRat (tauProdConjTermZB.sum M w) := by
    have h11 : Γ ⊢[PRAAx] one * one ≐ one := mul_one_right one
    have hcongr : Γ ⊢[PRAAx] RationalIntegerNormalization.normalize (tauProdConjTermZB.sum M w) (one * one) ≐
        RationalIntegerNormalization.normalize (tauProdConjTermZB.sum M w) one := by
      ipra_rw [h11] using [subst_normalize]
    exact hcongr.eqTrans (normalize_one _)
  have hsum_swap : Γ ⊢[PRAAx] ZT.eq (tauProdConjTermZB.sum M w)
      (pairCoordTermZB.rows.sum M (pairT M w)) := by
    have hstep1 : ZT.toZ Γ (tauProdConjTermZB.sum M w) =
        ZT.toZ Γ (outerSwapB3.rows.sum M (pairT M w)) := by
      refine ZB.toZ_sum_congr tauProdConjTermZB outerSwapB3.rows w (pairT M w) M ?_
      ipra_enter [_hu] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
      let Δu := lt (var 0) (sh M) :: Γ.map Fm.shift
      have hw_s : sh w = pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) :=
        subst_pairProdData (fun i => var i.succ) p m H g b b' A c
      have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
      have hL := hprod_val (Δ := Δu) (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) (var 0)
      have hR := outerSwapB3_row_eq (Δ := Δu) (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) (var 0)
      apply ZT.derive
      change ZT.toZ Δu (tauProdConjTermZB.val (var 0) (sh w)) =
        ZT.toZ Δu (outerSwapB3.rows.val (var 0) (pairT (sh M) (sh w)))
      rw [hw_s, hM_s, ZT.toZ_eq hL, hR]
    have hstep2 := ZB3.toZ_fubini (Γ := Γ) outerSwapB3 M M w
    have hstep3 : ZT.toZ Γ (outerSwapB3.cols.sum M (pairT M w)) =
        ZT.toZ Γ (pairCoordTermZB.rows.sum M (pairT M w)) := by
      refine ZB.toZ_sum_congr outerSwapB3.cols pairCoordTermZB.rows (pairT M w) (pairT M w) M ?_
      ipra_enter [_he₁] with [hM1, hc] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
      let Δe := lt (var 0) (sh M) :: Γ.map Fm.shift
      have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
      have hw_s : sh w = pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh A) (sh c) :=
        subst_pairProdData (fun i => var i.succ) p m H g b b' A c
      have hM1' : Δe ⊢[PRAAx] le one (wordSize (sh p) (sh m)) := by
        have h1 : Δe ⊢[PRAAx] le one (sh M) := hM1
        exact hM_s ▸ h1
      have hcol := outerSwapB3_col_eq (Δ := Δe)
        (p := sh p) (m := sh m) (H := sh H) (g := sh g) (b := sh b) (b' := sh b')
        (A := sh A) (c := sh c) (e₁ := var 0) hM1' hc
      change Δe ⊢[PRAAx] ZT.eq (outerSwapB3.cols.val (var 0) (pairT (sh M) (sh w)))
        (pairCoordTermZB.rows.val (var 0) (pairT (sh M) (sh w)))
      rw [hw_s, hM_s]
      exact hcol
    exact ZT.derive (hstep1.trans (hstep2.trans hstep3))
  exact hprod.eqTrans (hnorm_eq.eqTrans (ztToRat_congr hsum_swap))

/-! ### Section 4b — Cyclic pairing sum, Frobenius-orbit orthogonality, and canonical `tauVec` -/

/-- Packed parameter tuple `(p, m, H, g, b, b', c)` for Section 4b double/triple sums. -/
private def pairSumData (p m H g b b' c : PTm n) : PTm n :=
  pairT (pairT (pairT p m) (pairT H g)) (pairT (pairT b b') c)

ipra_subst pairSumData [subst_pairT]

/-- `ZB3` indexing `(A, e₁, pairSumData p m H g b b' c)` with value
`∑_{e₂ < M} [b·e₁ - b'·e₂ ≡ c (mod M)] · A_{P_{e₁}}(A) · A_{P_{e₂}}(A)`. -/
private def pairingAB3 : ZB3 :=
  let w := var 2
  let l := fstT w; let r := sndT w
  let p := fstT (fstT l); let m := sndT (fstT l)
  let H := fstT (sndT l); let g := sndT (sndT l)
  let b := fstT (fstT r); let b' := sndT (fstT r); let c := sndT r
  let M := wordSize p m
  let rval := pairCoordTermZB.rows.val (var 1) (pairT M (pairProdData p m H g b b' (var 0) c))
  { pos := rval.pos, neg := rval.neg }

private theorem pairingAB3_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' c A e₁ : PTm k) :
    let M := wordSize p m
    Δ ⊢[PRAAx] ZT.eq (ZB3.val pairingAB3 A e₁ (pairSumData p m H g b b' c))
      (pairCoordTermZB.rows.val e₁ (pairT M (pairProdData p m H g b b' A c))) := by
  intro M
  let w := pairSumData p m H g b b' c
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT w)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT w)) ≐ m :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hH : Δ ⊢[PRAAx] fstT (sndT (fstT w)) ≐ H :=
    (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Δ ⊢[PRAAx] sndT (sndT (fstT w)) ≐ g :=
    (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Δ ⊢[PRAAx] fstT (fstT (sndT w)) ≐ b :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hb' : Δ ⊢[PRAAx] sndT (fstT (sndT w)) ≐ b' :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hc : Δ ⊢[PRAAx] sndT (sndT w) ≐ c := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have harg : Δ ⊢[PRAAx]
      pairT (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))
        (pairProdData (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
          (fstT (sndT (fstT w))) (sndT (sndT (fstT w)))
          (fstT (fstT (sndT w))) (sndT (fstT (sndT w))) A (sndT (sndT w))) ≐
      pairT M (pairProdData p m H g b b' A c) := by
    ipra_congr (pairT (wordSize (var 0) (var 1))
        (pairProdData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) : PTm 8)
      with [hp, hm, hH, hg, hb, hb', .eqRefl A, hc]
      using [subst_pairT, subst_wordSize, subst_pairProdData]
  have hp_eq := congrInst2 pairCoordTermZB.rows.pos (.eqRefl e₁) harg
  have hn_eq := congrInst2 pairCoordTermZB.rows.neg (.eqRefl e₁) harg
  have hfold : ZT.subst ![A, e₁, w]
      (pairCoordTermZB.rows.val (var 1)
        (pairT (wordSize (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2)))))
          (pairProdData (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
            (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2))))
            (fstT (fstT (sndT (var 2)))) (sndT (fstT (sndT (var 2)))) (var 0) (sndT (sndT (var 2)))))) =
      pairCoordTermZB.rows.val e₁
        (pairT (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))
          (pairProdData (fstT (fstT (fstT w))) (sndT (fstT (fstT w)))
            (fstT (sndT (fstT w))) (sndT (sndT (fstT w)))
            (fstT (fstT (sndT w))) (sndT (fstT (sndT w))) A (sndT (sndT w)))) := by
    simp only [ZB.subst_val, subst_pairT, subst_wordSize, subst_pairProdData,
      subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply ZT.derive
  have heq : ZB3.val pairingAB3 A e₁ w = ZT.subst ![A, e₁, w]
      (pairCoordTermZB.rows.val (var 1)
        (pairT (wordSize (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2)))))
          (pairProdData (fstT (fstT (fstT (var 2)))) (sndT (fstT (fstT (var 2))))
            (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2))))
            (fstT (fstT (sndT (var 2)))) (sndT (fstT (sndT (var 2)))) (var 0) (sndT (sndT (var 2)))))) := rfl
  rw [heq, hfold]
  simp only [ZB.val, ZT.toZ, natEq hp_eq, natEq hn_eq]

/-- `ZB3` indexing `(A, e₂, pairT (pairSumData p m H g b b' c) e₁)` with value
`pairCoordTermZB.val e₁ e₂ (pairProdData p m H g b b' A c)`. -/
private def pairingInnerAB3 : ZB3 :=
  let z := var 2; let w := fstT z; let e₁ := sndT z
  let l := fstT w; let r := sndT w
  let p := fstT (fstT l); let m := sndT (fstT l)
  let H := fstT (sndT l); let g := sndT (sndT l)
  let b := fstT (fstT r); let b' := sndT (fstT r); let c := sndT r
  let v := ZB3.val pairCoordTermZB e₁ (var 1) (pairProdData p m H g b b' (var 0) c)
  { pos := v.pos, neg := v.neg }

private theorem pairingInnerAB3_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' c e₁ A e₂ : PTm k) :
    Δ ⊢[PRAAx] ZT.eq (ZB3.val pairingInnerAB3 A e₂ (pairT (pairSumData p m H g b b' c) e₁))
      (ZB3.val pairCoordTermZB e₁ e₂ (pairProdData p m H g b b' A c)) := by
  let w := pairSumData p m H g b b' c
  let z := pairT w e₁
  have hw : Δ ⊢[PRAAx] fstT z ≐ w := fst_pair w e₁
  have he₁ : Δ ⊢[PRAAx] sndT z ≐ e₁ := snd_pair w e₁
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT (fstT z))) ≐ p :=
    (congrFst (congrFst (congrFst hw))).eqTrans
      ((congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT (fstT z))) ≐ m :=
    (congrSnd (congrFst (congrFst hw))).eqTrans
      ((congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hH : Δ ⊢[PRAAx] fstT (sndT (fstT (fstT z))) ≐ H :=
    (congrFst (congrSnd (congrFst hw))).eqTrans
      ((congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hg : Δ ⊢[PRAAx] sndT (sndT (fstT (fstT z))) ≐ g :=
    (congrSnd (congrSnd (congrFst hw))).eqTrans
      ((congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have hb : Δ ⊢[PRAAx] fstT (fstT (sndT (fstT z))) ≐ b :=
    (congrFst (congrFst (congrSnd hw))).eqTrans
      ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hb' : Δ ⊢[PRAAx] sndT (fstT (sndT (fstT z))) ≐ b' :=
    (congrSnd (congrFst (congrSnd hw))).eqTrans
      ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hc : Δ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ c :=
    (congrSnd (congrSnd hw)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hpd : Δ ⊢[PRAAx]
      pairProdData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
        (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z))))
        (fstT (fstT (sndT (fstT z)))) (sndT (fstT (sndT (fstT z)))) A (sndT (sndT (fstT z))) ≐
      pairProdData p m H g b b' A c := by
    ipra_congr (pairProdData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [hp, hm, hH, hg, hb, hb', .eqRefl A, hc] using [subst_pairProdData]
  have hfold : ZT.subst ![A, e₂, z]
      (ZB3.val pairCoordTermZB (sndT (var 2)) (var 1)
        (pairProdData (fstT (fstT (fstT (fstT (var 2))))) (sndT (fstT (fstT (fstT (var 2)))))
          (fstT (sndT (fstT (fstT (var 2))))) (sndT (sndT (fstT (fstT (var 2)))))
          (fstT (fstT (sndT (fstT (var 2))))) (sndT (fstT (sndT (fstT (var 2)))))
          (var 0) (sndT (sndT (fstT (var 2)))))) =
      ZB3.val pairCoordTermZB (sndT z) e₂
        (pairProdData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
          (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z))))
          (fstT (fstT (sndT (fstT z)))) (sndT (fstT (sndT (fstT z)))) A (sndT (sndT (fstT z)))) := by
    simp only [ZB3.subst_val, subst_pairProdData, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hp_eq : Δ ⊢[PRAAx]
      (ZB3.val pairCoordTermZB (sndT z) e₂
        (pairProdData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
          (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z))))
          (fstT (fstT (sndT (fstT z)))) (sndT (fstT (sndT (fstT z)))) A (sndT (sndT (fstT z))))).pos ≐
      (ZB3.val pairCoordTermZB e₁ e₂ (pairProdData p m H g b b' A c)).pos := by
    ipra_congr ((ZB3.val pairCoordTermZB (var 0) (var 1) (var 2)).pos : PTm 3)
      with [he₁, .eqRefl e₂, hpd] using [ZB3.subst_val]
  have hn_eq : Δ ⊢[PRAAx]
      (ZB3.val pairCoordTermZB (sndT z) e₂
        (pairProdData (fstT (fstT (fstT (fstT z)))) (sndT (fstT (fstT (fstT z))))
          (fstT (sndT (fstT (fstT z)))) (sndT (sndT (fstT (fstT z))))
          (fstT (fstT (sndT (fstT z)))) (sndT (fstT (sndT (fstT z)))) A (sndT (sndT (fstT z))))).neg ≐
      (ZB3.val pairCoordTermZB e₁ e₂ (pairProdData p m H g b b' A c)).neg := by
    ipra_congr ((ZB3.val pairCoordTermZB (var 0) (var 1) (var 2)).neg : PTm 3)
      with [he₁, .eqRefl e₂, hpd] using [ZB3.subst_val]
  apply ZT.derive
  have heq : ZB3.val pairingInnerAB3 A e₂ z = ZT.subst ![A, e₂, z]
      (ZB3.val pairCoordTermZB (sndT (var 2)) (var 1)
        (pairProdData (fstT (fstT (fstT (fstT (var 2))))) (sndT (fstT (fstT (fstT (var 2)))))
          (fstT (sndT (fstT (fstT (var 2))))) (sndT (sndT (fstT (fstT (var 2)))))
          (fstT (fstT (sndT (fstT (var 2))))) (sndT (fstT (sndT (fstT (var 2)))))
          (var 0) (sndT (sndT (fstT (var 2)))))) := rfl
  rw [heq, hfold]
  simp only [ZT.toZ, natEq hp_eq, natEq hn_eq]

/-- Signed indicator `(e₂, pairT (pairT M c) (pairT (pairT b b') e₁)) ↦ [b·e₁ - b'·e₂ ≡ c (mod M)]`. -/
private def hitE2ZB : ZB :=
  let y := var 1
  let M := fstT (fstT y); let c := sndT (fstT y)
  let b := fstT (fstT (sndT y)); let b' := sndT (fstT (sndT y)); let e₁ := sndT (sndT y)
  ⟨eqb (modSub M (rem (b * e₁) M) (rem (b' * var 0) M)) c, zero⟩

private theorem hitE2ZB_val {k : ℕ} {Δ : List (Fm PTm k)} (M c b b' e₁ e₂ : PTm k) :
    Δ ⊢[PRAAx] ZT.eq (hitE2ZB.val e₂ (pairT (pairT M c) (pairT (pairT b b') e₁)))
      (ZT.ofNat (eqb (modSub M (rem (b * e₁) M) (rem (b' * e₂) M)) c)) := by
  let y := pairT (pairT M c) (pairT (pairT b b') e₁)
  have hM : Δ ⊢[PRAAx] fstT (fstT y) ≐ M := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hc : Δ ⊢[PRAAx] sndT (fstT y) ≐ c := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hb : Δ ⊢[PRAAx] fstT (fstT (sndT y)) ≐ b :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hb' : Δ ⊢[PRAAx] sndT (fstT (sndT y)) ≐ b' :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have he₁ : Δ ⊢[PRAAx] sndT (sndT y) ≐ e₁ := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have heqb : Δ ⊢[PRAAx]
      eqb (modSub (fstT (fstT y)) (rem (fstT (fstT (sndT y)) * sndT (sndT y)) (fstT (fstT y)))
        (rem (sndT (fstT (sndT y)) * e₂) (fstT (fstT y)))) (sndT (fstT y)) ≐
      eqb (modSub M (rem (b * e₁) M) (rem (b' * e₂) M)) c := by
    ipra_congr (eqb (modSub (var 0) (rem (var 2 * var 4) (var 0)) (rem (var 3 * var 5) (var 0))) (var 1) : PTm 6)
      with [hM, hc, hb, hb', he₁, .eqRefl e₂] using [subst_eqb_local, subst_modSub, subst_rem]
  apply ZT.derive
  change ZT.toZ Δ (ZT.mk (Syn.subst ![e₂, y] hitE2ZB.pos) (Syn.subst ![e₂, y] hitE2ZB.neg)) = _
  simp only [hitE2ZB, subst_eqb_local, subst_modSub, subst_rem, PTm.subst_mul, PTm.subst_zero,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ZT.toZ, ZT.ofNat, natEq heqb]

/-- `ZB3` indexing `(e₁, h, pairSumData p m H g b b' c)` with value
`[e₁ · modSub M b (b' · p^h) ≡ c (mod M)]`. -/
private def frobHitRowB3 : ZB3 :=
  let w := var 2
  let l := fstT w; let r := sndT w
  let p := fstT (fstT l); let m := sndT (fstT l)
  let b := fstT (fstT r); let b' := sndT (fstT r); let c := sndT r
  let M := wordSize p m
  ⟨eqb (rem (var 0 * modSub M b (b' * pw p (var 1))) M) c, zero⟩

private theorem frobHitRowB3_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' c e₁ h : PTm k) :
    let M := wordSize p m
    Δ ⊢[PRAAx] ZT.eq (ZB3.val frobHitRowB3 e₁ h (pairSumData p m H g b b' c))
      (ZT.ofNat (eqb (rem (e₁ * modSub M b (b' * pw p h)) M) c)) := by
  intro M
  let w := pairSumData p m H g b b' c
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT w)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT w)) ≐ m :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hb : Δ ⊢[PRAAx] fstT (fstT (sndT w)) ≐ b :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hb' : Δ ⊢[PRAAx] sndT (fstT (sndT w)) ≐ b' :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hc : Δ ⊢[PRAAx] sndT (sndT w) ≐ c := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hM : Δ ⊢[PRAAx] wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))) ≐ M := by
    ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp, hm] using [subst_wordSize]
  have heqb : Δ ⊢[PRAAx]
      eqb (rem (e₁ * modSub (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))
        (fstT (fstT (sndT w))) (sndT (fstT (sndT w)) * pw (fstT (fstT (fstT w))) h))
        (wordSize (fstT (fstT (fstT w))) (sndT (fstT (fstT w))))) (sndT (sndT w)) ≐
      eqb (rem (e₁ * modSub M b (b' * pw p h)) M) c := by
    ipra_congr (eqb (rem (var 5 * modSub (var 0) (var 2) (var 3 * pw (var 1) (var 6))) (var 0)) (var 4) : PTm 7)
      with [hM, hp, hb, hb', hc, .eqRefl e₁, .eqRefl h]
      using [subst_eqb_local, subst_rem, subst_modSub, subst_pw_local]
  apply ZT.derive
  change ZT.toZ Δ (ZT.mk (Syn.subst ![e₁, h, w] frobHitRowB3.pos) (Syn.subst ![e₁, h, w] frobHitRowB3.neg)) = _
  simp only [frobHitRowB3, subst_eqb_local, subst_rem, subst_modSub, subst_wordSize,
    subst_pw_local, PTm.subst_mul, PTm.subst_zero, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ZT.toZ, ZT.ofNat, natEq heqb]

private theorem hitDiff_eq_dilate_modSub {k : ℕ} {Δ : List (Fm PTm k)}
    {M p b b' e₁ h : PTm k} (hM : Δ ⊢[PRAAx] le one M) :
    Δ ⊢[PRAAx]
      modSub M (rem (b * e₁) M) (rem (b' * rem (e₁ * pw p h) M) M) ≐
      rem (e₁ * modSub M b (b' * pw p h)) M := by
  have hMp := pos_of_one_le hM
  have h1 : Δ ⊢[PRAAx] rem (b * e₁) M ≐ rem (e₁ * b) M :=
    congrAp2 remF (mul_comm b e₁) (.eqRefl M)
  have h2 : Δ ⊢[PRAAx] rem (b' * rem (e₁ * pw p h) M) M ≐ rem (e₁ * (b' * pw p h)) M :=
    (Foundations.ChineseRemainder.rem_mul_congr_both hMp
      (.eqRefl (rem b' M)) (rem_idem (x := e₁ * pw p h) hMp)).eqTrans
      (congrAp2 remF (by ipra_ring) (.eqRefl M))
  have hc : Δ ⊢[PRAAx]
      modSub M (rem (b * e₁) M) (rem (b' * rem (e₁ * pw p h) M) M) ≐
      modSub M (rem (e₁ * b) M) (rem (e₁ * (b' * pw p h)) M) := by
    ipra_congr (modSub (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl M, h1, h2] using [subst_modSub]
  exact hc.eqTrans (dilate_modSub e₁ b (b' * pw p h) hM)

/-- Auxiliary `ZB` for evaluating the `e₂`-sum of `primaryValue(e₁) * primaryValue(e₂)`. -/
private def pairPrimaryMulZB : ZB :=
  let z := var 1
  let p := fstT (fstT (fstT z)); let m := sndT (fstT (fstT z))
  let H := fstT (sndT (fstT z)); let g := sndT (sndT (fstT z))
  let e₁ := fstT (sndT z); let e₂ := sndT (sndT z)
  let p1 := primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) (var 0)
  let p2 := primaryValue p m (expDegree p m H g e₂) (expLower p m H g e₂) (var 0)
  ⟨p1.pos * p2.pos + p1.neg * p2.neg, p1.pos * p2.neg + p1.neg * p2.pos⟩

private theorem pairPrimaryMulZB_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g e₁ e₂ A : PTm k) :
    Δ ⊢[PRAAx] ZT.eq
      (pairPrimaryMulZB.val A (pairT (pairT (pairT p m) (pairT H g)) (pairT e₁ e₂)))
      (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A *
       primaryValue p m (expDegree p m H g e₂) (expLower p m H g e₂) A) := by
  let z := pairT (pairT (pairT p m) (pairT H g)) (pairT e₁ e₂)
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p :=
    (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ m :=
    (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hH : Δ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ H :=
    (congrFst (congrSnd (fst_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hg : Δ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ g :=
    (congrSnd (congrSnd (fst_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have he₁ : Δ ⊢[PRAAx] fstT (sndT z) ≐ e₁ := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have he₂ : Δ ⊢[PRAAx] sndT (sndT z) ≐ e₂ := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  let p1t := primaryValue (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
    (expDegree (fstT (fstT (fstT z))) (sndT (fstT (fstT z))) (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) (fstT (sndT z)))
    (expLower (fstT (fstT (fstT z))) (sndT (fstT (fstT z))) (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) (fstT (sndT z))) A
  let p2t := primaryValue (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
    (expDegree (fstT (fstT (fstT z))) (sndT (fstT (fstT z))) (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) (sndT (sndT z)))
    (expLower (fstT (fstT (fstT z))) (sndT (fstT (fstT z))) (fstT (sndT (fstT z))) (sndT (sndT (fstT z))) (sndT (sndT z))) A
  have hp1 : Δ ⊢[PRAAx] ZT.eq p1t (primaryValue p m (expDegree p m H g e₁) (expLower p m H g e₁) A) := by
    have hpos := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 4))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5)).pos : PTm 6)
        with [hp, hm, hH, hg, he₁, .eqRefl A] using [subst_primaryValue, subst_expDegree, subst_expLower]
    have hneg := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 4))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5)).neg : PTm 6)
        with [hp, hm, hH, hg, he₁, .eqRefl A] using [subst_primaryValue, subst_expDegree, subst_expLower]
    apply ZT.derive; simp only [p1t, ZT.toZ, natEq hpos, natEq hneg]
  have hp2 : Δ ⊢[PRAAx] ZT.eq p2t (primaryValue p m (expDegree p m H g e₂) (expLower p m H g e₂) A) := by
    have hpos := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 4))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5)).pos : PTm 6)
        with [hp, hm, hH, hg, he₂, .eqRefl A] using [subst_primaryValue, subst_expDegree, subst_expLower]
    have hneg := by
      ipra_congr ((primaryValue (var 0) (var 1) (expDegree (var 0) (var 1) (var 2) (var 3) (var 4))
        (expLower (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5)).neg : PTm 6)
        with [hp, hm, hH, hg, he₂, .eqRefl A] using [subst_primaryValue, subst_expDegree, subst_expLower]
    apply ZT.derive; simp only [p2t, ZT.toZ, natEq hpos, natEq hneg]
  have hf1 : ZT.subst ![A, z]
      (primaryValue (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (expDegree (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
          (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (fstT (sndT (var 1))))
        (expLower (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
          (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (fstT (sndT (var 1))))
        (var 0)) = p1t := by
    simp only [p1t, subst_primaryValue, subst_expDegree, subst_expLower, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hf2 : ZT.subst ![A, z]
      (primaryValue (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (expDegree (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
          (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (sndT (sndT (var 1))))
        (expLower (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
          (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1)))) (sndT (sndT (var 1))))
        (var 0)) = p2t := by
    simp only [p2t, subst_primaryValue, subst_expDegree, subst_expLower, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hf1p := congrArg ZT.pos hf1; have hf1n := congrArg ZT.neg hf1
  have hf2p := congrArg ZT.pos hf2; have hf2n := congrArg ZT.neg hf2
  dsimp only [ZT.subst] at hf1p hf1n hf2p hf2n
  apply ZT.derive
  have heq : pairPrimaryMulZB.val A z =
      ZT.mk (Syn.subst ![A, z] pairPrimaryMulZB.pos) (Syn.subst ![A, z] pairPrimaryMulZB.neg) := rfl
  rw [heq, ZT.toZ_mul]
  simp only [pairPrimaryMulZB, PTm.subst_mul, PTm.subst_add, ZT.toZ]
  rw [hf1p, hf1n, hf2p, hf2n]
  have hp1z := ZT.toZ_eq hp1; have hp2z := ZT.toZ_eq hp2
  simp only [ZT.toZ] at hp1z hp2z
  have hfac : (Groth.ι (Q.mk Δ (p1t.pos * p2t.pos + p1t.neg * p2t.neg)) -
      Groth.ι (Q.mk Δ (p1t.pos * p2t.neg + p1t.neg * p2t.pos))) =
      (Groth.ι (Q.mk Δ p1t.pos) - Groth.ι (Q.mk Δ p1t.neg)) *
        (Groth.ι (Q.mk Δ p2t.pos) - Groth.ι (Q.mk Δ p2t.neg)) := by
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]; ring
  rw [hfac, hp1z, hp2z]

/-- Shift-free fixed-`e₁` cleared identity: multiplying the `e₁`-column of `pairingAB3` by
`M = p^m - 1` equals `|GL_m(𝔽_p)|` times the Frobenius-hit sum over `h < m`. -/
private theorem tauVec_fixed_e1_cleared {k : ℕ} {Δ : List (Fm PTm k)}
    {p m H g b b' c e₁ : PTm k}
    (hf : Δ ⊢[PRAAx] valid p m H) (hg : Δ ⊢[PRAAx] generator p m H g)
    (he₁ : Δ ⊢[PRAAx] lt e₁ (wordSize p m)) :
    let M := wordSize p m
    Δ ⊢[PRAAx] ZT.eq
      (ZT.ofNat M * pairingAB3.cols.val e₁ (pairT (size p m m) (pairSumData p m H g b b' c)))
      (ZT.ofNat (glOrder p m) * frobHitRowB3.rows.val e₁ (pairT m (pairSumData p m H g b b' c))) := by
  intro M
  let w := pairSumData p m H g b b' c
  let S := size p m m
  let d := expDegree p m H g e₁
  let He := expLower p m H g e₁
  let q := quo m d
  have hM : Δ ⊢[PRAAx] le one M :=
    wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  have hval := expLabel_valid hf hg (e := e₁)
  have hd_vf : Δ ⊢[PRAAx] valid p d He := hval.andE₁
  have hd_nz : Δ ⊢[PRAAx] neg (d ≐ one ⋏ He ≐ zero) := hval.andE₂.andE₁
  have hq_pos : Δ ⊢[PRAAx] le one q := hval.andE₂.andE₂.andE₂.andE₁
  have hdq : Δ ⊢[PRAAx] d * q ≐ m := hval.andE₂.andE₂.andE₂.andE₂
  -- Step 1: swap A and e₂ in the fixed-e₁ column using pairingInnerAB3
  have hcol_eq : ZT.toZ Δ (pairingAB3.cols.val e₁ (pairT S w)) =
      ZT.toZ Δ (pairingInnerAB3.rows.sum S (pairT M (pairT w e₁))) := by
    rw [ZT.toZ_eq (ZB3.cols_val (Γ := Δ) pairingAB3 e₁ S w)]
    refine ZB.toZ_sum_congr pairingAB3.colBody pairingInnerAB3.rows (pairT e₁ w) (pairT M (pairT w e₁)) S ?_
    ipra_enter [_hA] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
    let ΔA := lt (var 0) (sh S) :: Δ.map Fm.shift
    have hcb : ΔA ⊢[PRAAx] ZT.eq
        (pairingAB3.colBody.val (var 0) (pairT (sh e₁) (sh w)))
        (ZB3.val pairingAB3 (var 0) (sh e₁) (sh w)) :=
      ZB3.colBody_val (Γ := ΔA) pairingAB3 (var 0) (sh e₁) (sh w)
    have hpb := pairingAB3_val (Δ := ΔA) (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c) (var 0) (sh e₁)
    have hw_s : sh w = pairSumData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c) :=
      subst_pairSumData (fun i => var i.succ) p m H g b b' c
    have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
    have hrow : ΔA ⊢[PRAAx] ZT.eq
        (pairingInnerAB3.rows.val (var 0) (pairT (sh M) (pairT (sh w) (sh e₁))))
        (pairingInnerAB3.rowBody.sum (sh M) (pairT (var 0) (pairT (sh w) (sh e₁)))) :=
      ZB3.rows_val (Γ := ΔA) pairingInnerAB3 (var 0) (sh M) (pairT (sh w) (sh e₁))
    have hinner : ZT.toZ ΔA
        (pairCoordTermZB.rows.val (sh e₁) (pairT (sh M) (pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (var 0) (sh c)))) =
        ZT.toZ ΔA (pairingInnerAB3.rowBody.sum (sh M) (pairT (var 0) (pairT (sh w) (sh e₁)))) := by
      rw [ZT.toZ_eq (ZB3.rows_val (Γ := ΔA) pairCoordTermZB (sh e₁) (sh M) _)]
      refine ZB.toZ_sum_congr pairCoordTermZB.rowBody pairingInnerAB3.rowBody _ _ (sh M) ?_
      ipra_enter [_he₂] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
      let sh2 (t : PTm (k + 1)) : PTm (k + 2) := Syn.subst (fun i => var i.succ) t
      let Δ2 := lt (var 0) (sh2 (sh M)) :: ΔA.map Fm.shift
      have hrb1 := ZB3.rowBody_val (Γ := Δ2) pairCoordTermZB (sh2 (sh e₁)) (var 0)
        (pairProdData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (sh2 (var 0)) (sh2 (sh c)))
      have hrb2 := ZB3.rowBody_val (Γ := Δ2) pairingInnerAB3 (sh2 (var 0)) (var 0)
        (pairT (pairSumData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (sh2 (sh c))) (sh2 (sh e₁)))
      have hiv := pairingInnerAB3_val (Δ := Δ2) (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g))
        (sh2 (sh b)) (sh2 (sh b')) (sh2 (sh c)) (sh2 (sh e₁)) (sh2 (var 0)) (var 0)
      have hpd_s : sh2 (pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (var 0) (sh c)) =
          pairProdData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (sh2 (var 0)) (sh2 (sh c)) :=
        subst_pairProdData (fun i => var i.succ) _ _ _ _ _ _ _ _
      have hw_s2 : sh2 (sh w) = pairSumData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (sh2 (sh c)) := by
        rw [hw_s]; exact subst_pairSumData (fun i => var i.succ) _ _ _ _ _ _ _
      have hsh2_var : sh2 (var 0) = var 1 := by simp [sh2, Syn.subst_var]
      have hrb1' : Δ2 ⊢[PRAAx] ZT.eq
          (pairCoordTermZB.rowBody.val (var 0)
            (pairT (sh2 (sh e₁))
              (pairProdData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (var 1) (sh2 (sh c)))))
          (ZB3.val pairCoordTermZB (sh2 (sh e₁)) (var 0)
            (pairProdData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (var 1) (sh2 (sh c)))) := by
        simpa only [hpd_s, hsh2_var] using hrb1
      have hrb2' : Δ2 ⊢[PRAAx] ZT.eq
          (pairingInnerAB3.rowBody.val (var 0) (pairT (var 1) (pairT (sh2 (sh w)) (sh2 (sh e₁)))))
          (ZB3.val pairingInnerAB3 (var 1) (var 0)
            (pairT (pairSumData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (sh2 (sh c))) (sh2 (sh e₁)))) := by
        simpa only [hw_s2, hsh2_var] using hrb2
      have hiv' : Δ2 ⊢[PRAAx] ZT.eq
          (ZB3.val pairingInnerAB3 (var 1) (var 0)
            (pairT (pairSumData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (sh2 (sh c))) (sh2 (sh e₁))))
          (ZB3.val pairCoordTermZB (sh2 (sh e₁)) (var 0)
            (pairProdData (sh2 (sh p)) (sh2 (sh m)) (sh2 (sh H)) (sh2 (sh g)) (sh2 (sh b)) (sh2 (sh b')) (var 1) (sh2 (sh c)))) := by
        simpa only [hsh2_var] using hiv
      apply ZT.derive
      exact (ZT.toZ_eq hrb1').trans ((ZT.toZ_eq hiv').symm.trans (ZT.toZ_eq hrb2').symm)
    apply ZT.derive
    have hpb' : ΔA ⊢[PRAAx] ZT.eq (ZB3.val pairingAB3 (var 0) (sh e₁) (sh w))
        (pairCoordTermZB.rows.val (sh e₁) (pairT (sh M) (pairProdData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (var 0) (sh c)))) := by
      rw [hw_s, hM_s]; exact hpb
    exact (ZT.toZ_eq hcb).trans ((ZT.toZ_eq hpb').trans (hinner.trans (ZT.toZ_eq hrow).symm))
  have hswap := ZB3.toZ_fubini (Γ := Δ) pairingInnerAB3 S M (pairT w e₁)
  -- Step 2: evaluate each e₂-column of pairingInnerAB3 multiplied by M
  let fiberZB : ZB :=
    let hit := eqb (expLabel (fstT (fstT (var 1))) (sndT (fstT (var 1)))
      (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))))
      (expLabel (fstT (fstT (var 1))) (sndT (fstT (var 1)))
      (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (var 0))
    let yy := sndT (sndT (sndT (var 1)))
    ⟨hit * inst2 hitE2ZB.pos (var 0) yy, hit * inst2 hitE2ZB.neg (var 0) yy⟩
  let orbZB : ZB :=
    let idx := rem (fstT (sndT (var 1)) * pw (fstT (fstT (var 1))) (var 0)) (sndT (fstT (var 1)))
    let yy := sndT (sndT (var 1))
    ⟨inst2 hitE2ZB.pos idx yy, inst2 hitE2ZB.neg idx yy⟩
  let yHit := pairT (pairT M c) (pairT (pairT b b') e₁)
  let zF := pairT (pairT p m) (pairT (pairT H g) (pairT e₁ yHit))
  let zO := pairT (pairT p M) (pairT e₁ yHit)
  have hcol_e2 : ZT.toZ Δ (ZT.ofNat M) * ZT.toZ Δ (pairingInnerAB3.cols.sum M (pairT S (pairT w e₁))) =
      ZT.toZ Δ (ZT.ofNat (glOrder p m) * ZT.ofNat q) * ZT.toZ Δ (fiberZB.sum M zF) := by
    let constK := ZT.ofNat (glOrder p m) * ZT.ofNat q
    -- Scale both sides via a shared body identity over e₂ < M
    have he2_eq : ∀ {r : ℕ} {Δr : List (Fm PTm r)}
        (p1 m1 H1 g1 b1 b1' c1 e1' e2' : PTm r),
        (Δr ⊢[PRAAx] valid p1 m1 H1) → (Δr ⊢[PRAAx] generator p1 m1 H1 g1) →
        let M1 := wordSize p1 m1; let S1 := size p1 m1 m1
        let d1 := expDegree p1 m1 H1 g1 e1'; let He1 := expLower p1 m1 H1 g1 e1'
        let q1 := quo m1 d1
        let w1 := pairSumData p1 m1 H1 g1 b1 b1' c1
        let y1 := pairT (pairT M1 c1) (pairT (pairT b1 b1') e1')
        Δr ⊢[PRAAx] ZT.eq
          (ZT.ofNat M1 * pairingInnerAB3.cols.val e2' (pairT S1 (pairT w1 e1')))
          ((ZT.ofNat (glOrder p1 m1) * ZT.ofNat q1) *
            fiberZB.val e2' (pairT (pairT p1 m1) (pairT (pairT H1 g1) (pairT e1' y1)))) := by
      intro r Δr p1 m1 H1 g1 b1 b1' c1 e1' e2' hf1 hg1 M1 S1 d1 He1 q1 w1 y1
      have hval1 := expLabel_valid hf1 hg1 (e := e1')
      have hval2 := expLabel_valid hf1 hg1 (e := e2')
      have hhit_ind := hitE2ZB_val (Δ := Δr) M1 c1 b1 b1' e1' e2'
      let zf1 := pairT (pairT p1 m1) (pairT (pairT H1 g1) (pairT e1' y1))
      have hfv : Δr ⊢[PRAAx] ZT.eq (fiberZB.val e2' zf1)
          (ZT.ofNat (eqb (expLabel p1 m1 H1 g1 e1') (expLabel p1 m1 H1 g1 e2')) * hitE2ZB.val e2' y1) := by
        have hp' : Δr ⊢[PRAAx] fstT (fstT zf1) ≐ p1 := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
        have hm' : Δr ⊢[PRAAx] sndT (fstT zf1) ≐ m1 := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
        have hH' : Δr ⊢[PRAAx] fstT (fstT (sndT zf1)) ≐ H1 :=
          (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
        have hg' : Δr ⊢[PRAAx] sndT (fstT (sndT zf1)) ≐ g1 :=
          (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
        have he1p : Δr ⊢[PRAAx] fstT (sndT (sndT zf1)) ≐ e1' :=
          (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
        have hy' : Δr ⊢[PRAAx] sndT (sndT (sndT zf1)) ≐ y1 :=
          (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
        have hl1 : Δr ⊢[PRAAx] expLabel (fstT (fstT zf1)) (sndT (fstT zf1))
            (fstT (fstT (sndT zf1))) (sndT (fstT (sndT zf1))) (fstT (sndT (sndT zf1))) ≐
            expLabel p1 m1 H1 g1 e1' := by
          ipra_congr (expLabel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
            with [hp', hm', hH', hg', he1p] using [subst_expLabel]
        have hl2 : Δr ⊢[PRAAx] expLabel (fstT (fstT zf1)) (sndT (fstT zf1))
            (fstT (fstT (sndT zf1))) (sndT (fstT (sndT zf1))) e2' ≐
            expLabel p1 m1 H1 g1 e2' := by
          ipra_congr (expLabel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
            with [hp', hm', hH', hg', .eqRefl e2'] using [subst_expLabel]
        have hh1 := congrEqb hl1 hl2
        have hp_i := congrInst2 hitE2ZB.pos (.eqRefl e2') hy'
        have hn_i := congrInst2 hitE2ZB.neg (.eqRefl e2') hy'
        apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_ofNat]
        change ZT.toZ Δr (ZT.mk (Syn.subst ![e2', zf1] fiberZB.pos) (Syn.subst ![e2', zf1] fiberZB.neg)) = _
        simp only [fiberZB, PTm.subst_mul, subst_eqb_local, subst_expLabel, subst_inst2,
          subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          ZB.val, ZT.toZ, Q.mk_mul, map_mul, natEq hh1, natEq hp_i, natEq hn_i]
        ring
      -- Factor indicator out of the A-sum
      let hitBit := eqb (modSub M1 (rem (b1 * e1') M1) (rem (b1' * e2') M1)) c1
      let pairA := pairT (pairT (pairT p1 m1) (pairT H1 g1)) (pairT e1' e2')
      have hsc_A : Δr ⊢[PRAAx] ZT.eq
          (pairingInnerAB3.colBody.sum S1 (pairT e2' (pairT w1 e1')))
          (ZT.ofNat hitBit * pairPrimaryMulZB.sum S1 pairA) := by
        apply ZT.derive
        rw [ZT.toZ_mul]
        refine ZB.toZ_sum_scale pairingInnerAB3.colBody pairPrimaryMulZB (ZT.ofNat hitBit) S1 _ _ ?_
        ipra_enter [_hA] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
        let sh (t : PTm r) : PTm (r + 1) := Syn.subst (fun i => var i.succ) t
        let ΔA := lt (var 0) (sh S1) :: Δr.map Fm.shift
        have hcb := ZB3.colBody_val (Γ := ΔA) pairingInnerAB3 (var 0) (sh e2') (pairT (sh w1) (sh e1'))
        have hiv := pairingInnerAB3_val (Δ := ΔA) (sh p1) (sh m1) (sh H1) (sh g1) (sh b1) (sh b1') (sh c1) (sh e1') (var 0) (sh e2')
        have hpct := pairCoordTermZB_val (Δ := ΔA) (sh p1) (sh m1) (sh H1) (sh g1) (sh b1) (sh b1') (var 0) (sh c1) (sh e1') (sh e2')
        have hpmv := pairPrimaryMulZB_val (Δ := ΔA) (sh p1) (sh m1) (sh H1) (sh g1) (sh e1') (sh e2') (var 0)
        have hw1_s : sh w1 = pairSumData (sh p1) (sh m1) (sh H1) (sh g1) (sh b1) (sh b1') (sh c1) :=
          subst_pairSumData (fun i => var i.succ) p1 m1 H1 g1 b1 b1' c1
        have hpairA_s : Syn.subst (fun i => var i.succ) pairA =
            pairT (pairT (pairT (sh p1) (sh m1)) (pairT (sh H1) (sh g1))) (pairT (sh e1') (sh e2')) := by
          simp only [sh, pairA, subst_pairT]
        have hhit_s : Syn.subst (fun i => var i.succ) hitBit =
            eqb (modSub (wordSize (sh p1) (sh m1))
              (rem (sh b1 * sh e1') (wordSize (sh p1) (sh m1)))
              (rem (sh b1' * sh e2') (wordSize (sh p1) (sh m1)))) (sh c1) := by
          simp only [sh, hitBit, M1, subst_eqb_local, subst_modSub, subst_rem,
            PTm.subst_mul, subst_wordSize]
        apply ZT.derive
        rw [ZT.toZ_eq hcb, hw1_s, ZT.toZ_eq hiv, ZT.toZ_eq hpct, ZT.toZ_mul, ZT.toZ_mul,
          hpairA_s, hhit_s]
        have hrhs : ZT.toZ ΔA (ZT.ofNat (eqb (modSub (wordSize (sh p1) (sh m1))
            (rem (sh b1 * sh e1') (wordSize (sh p1) (sh m1)))
            (rem (sh b1' * sh e2') (wordSize (sh p1) (sh m1)))) (sh c1)) *
            pairPrimaryMulZB.val (var 0) (pairT (pairT (pairT (sh p1) (sh m1)) (pairT (sh H1) (sh g1))) (pairT (sh e1') (sh e2')))) =
            ZT.toZ ΔA (ZT.ofNat (eqb (modSub (wordSize (sh p1) (sh m1))
            (rem (sh b1 * sh e1') (wordSize (sh p1) (sh m1)))
            (rem (sh b1' * sh e2') (wordSize (sh p1) (sh m1)))) (sh c1))) *
            ZT.toZ ΔA (pairPrimaryMulZB.val (var 0) (pairT (pairT (pairT (sh p1) (sh m1)) (pairT (sh H1) (sh g1))) (pairT (sh e1') (sh e2')))) :=
          ZT.toZ_mul _ _
        rw [hrhs, ZT.toZ_eq hpmv, ZT.toZ_mul]
      -- Case split on expLabel e1' = expLabel e2'
      refine .orE (eq_or_ne (expLabel p1 m1 H1 g1 e1') (expLabel p1 m1 H1 g1 e2')) ?_ ?_
      · let Δeq := (expLabel p1 m1 H1 g1 e1' ≐ expLabel p1 m1 H1 g1 e2') :: Δr
        have hd_eq : Δeq ⊢[PRAAx] d1 ≐ expDegree p1 m1 H1 g1 e2' :=
          (fst_pair d1 He1).eqSymm.eqTrans ((congrFst Prf.hyp0).eqTrans (fst_pair _ _))
        have hH_eq : Δeq ⊢[PRAAx] He1 ≐ expLower p1 m1 H1 g1 e2' :=
          (snd_pair d1 He1).eqSymm.eqTrans ((congrSnd Prf.hyp0).eqTrans (snd_pair _ _))
        have hAsum : ZT.toZ Δeq (pairPrimaryMulZB.sum S1 pairA) =
            ZT.toZ Δeq (primarySqZB.sum S1 (pairT (pairT p1 m1) (pairT d1 He1))) := by
          refine ZB.toZ_sum_congr pairPrimaryMulZB primarySqZB pairA _ S1 ?_
          ipra_enter [_hA] with [hd_eq, hH_eq] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
          let sh (t : PTm r) : PTm (r + 1) := Syn.subst (fun i => var i.succ) t
          let ΔA := lt (var 0) (sh S1) :: Δeq.map Fm.shift
          have hpm := pairPrimaryMulZB_val (Δ := ΔA) (sh p1) (sh m1) (sh H1) (sh g1) (sh e1') (sh e2') (var 0)
          have hsqv := primarySqZB_val (Γ := ΔA) (sh p1) (sh m1) (sh d1) (sh He1) (var 0)
          have hpairA_s : sh pairA = pairT (pairT (pairT (sh p1) (sh m1)) (pairT (sh H1) (sh g1))) (pairT (sh e1') (sh e2')) := by
            simp only [sh, pairA, subst_pairT]
          have hd_eq' : ΔA ⊢[PRAAx] expDegree (sh p1) (sh m1) (sh H1) (sh g1) (sh e2') ≐ sh d1 :=
            by simpa only [sh, d1, subst_expDegree] using hd_eq.eqSymm
          have hH_eq' : ΔA ⊢[PRAAx] expLower (sh p1) (sh m1) (sh H1) (sh g1) (sh e2') ≐ sh He1 :=
            by simpa only [sh, He1, subst_expLower] using hH_eq.eqSymm
          have hp2_eq : ΔA ⊢[PRAAx] ZT.eq
              (primaryValue (sh p1) (sh m1) (expDegree (sh p1) (sh m1) (sh H1) (sh g1) (sh e2'))
                (expLower (sh p1) (sh m1) (sh H1) (sh g1) (sh e2')) (var 0))
              (primaryValue (sh p1) (sh m1) (sh d1) (sh He1) (var 0)) := by
            ipra_rw [hd_eq', hH_eq'] using [ZT.subst_eq, subst_primaryValue]
            exact zt_eq_refl
          apply ZT.derive
          change ZT.toZ ΔA (pairPrimaryMulZB.val (var 0) (sh pairA)) =
            ZT.toZ ΔA (primarySqZB.val (var 0) (pairT (pairT (sh p1) (sh m1)) (pairT (sh d1) (sh He1))))
          rw [hpairA_s, ZT.toZ_eq hpm, ZT.toZ_eq hsqv, ZT.toZ_mul, ZT.toZ_eq hp2_eq]
          simp only [sh, d1, He1, subst_expDegree, subst_expLower, ZT.sq, ZT.toZ_mul]
        have hdq_w : Δeq ⊢[PRAAx] d1 * q1 ≐ m1 := hval1.andE₂.andE₂.andE₂.andE₂.wk
        have hcl0 := primary_raw_sq_sum_cleared (Γ := Δeq) (p := p1) (d := d1) (H := He1) (m := q1)
          hval1.andE₁.wk hval1.andE₂.andE₁.wk hval1.andE₂.andE₂.andE₂.andE₁.wk
        have hcl : Δeq ⊢[PRAAx] ZT.eq
            (ZT.ofNat M1 * primarySqZB.sum S1 (pairT (pairT p1 m1) (pairT d1 He1)))
            (ZT.ofNat (q1 * glOrder p1 m1)) := by
          ipra_rw [hdq_w] at hcl0 using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_sum,
            subst_size, subst_pairT, PTm.subst_monus, subst_pw_local, subst_glOrder]
          exact hcl0
        apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_eq (ZB3.cols_val (Γ := Δeq) pairingInnerAB3 e2' S1 (pairT w1 e1')),
          ZT.toZ_eq hsc_A.wk, ZT.toZ_mul, hAsum]
        have hclz := ZT.toZ_eq hcl
        rw [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat] at hclz
        rw [ZT.toZ_mul, ZT.toZ_eq hfv.wk, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hhit_ind.wk]
        simp only [ZT.toZ_ofNat]
        rw [natEq (eqb_of_eq Prf.hyp0)]
        calc
          Groth.ι (Q.mk Δeq M1) * (Groth.ι (Q.mk Δeq hitBit) * ZT.toZ Δeq (primarySqZB.sum S1 _))
              = Groth.ι (Q.mk Δeq hitBit) * (Groth.ι (Q.mk Δeq M1) * ZT.toZ Δeq (primarySqZB.sum S1 _)) := by ring
          _ = Groth.ι (Q.mk Δeq hitBit) * Groth.ι (Q.mk Δeq (q1 * glOrder p1 m1)) := by
              rw [hclz]
          _ = (Groth.ι (Q.mk Δeq (glOrder p1 m1)) * Groth.ι (Q.mk Δeq q1)) *
              (Groth.ι (Q.mk Δeq one) * Groth.ι (Q.mk Δeq hitBit)) := by
              rw [show (one : PTm r) = succ zero from rfl, Q.mk_mul, Q.mk_one, map_mul, map_one]
              ring
      · let Δne := (neg (expLabel p1 m1 H1 g1 e1' ≐ expLabel p1 m1 H1 g1 e2')) :: Δr
        have hne_pair : Δne ⊢[PRAAx] neg (d1 ≐ expDegree p1 m1 H1 g1 e2' ⋏ He1 ≐ expLower p1 m1 H1 g1 e2') :=
          .impI (Prf.hyp1.impE (congrPairT Prf.hyp0.andE₁ Prf.hyp0.andE₂))
        have hA0 : ZT.toZ Δne (pairPrimaryMulZB.sum S1 pairA) = 0 := by
          have h0 : Δne ⊢[PRAAx] ZT.eq (pairPrimaryMulZB.sum S1 pairA) (ZT.ofNat zero) := by
            have hf1_w : Δne ⊢[PRAAx] valid p1 m1 H1 := hf1.wk
            have hval1_w := hval1.wk (ψ := neg (expLabel p1 m1 H1 g1 e1' ≐ expLabel p1 m1 H1 g1 e2'))
            have hval2_w := hval2.wk (ψ := neg (expLabel p1 m1 H1 g1 e1' ≐ expLabel p1 m1 H1 g1 e2'))
            refine zt_sum_eq_zero_of_all_zero pairPrimaryMulZB S1 pairA ?_
            ipra_enter [hA] with [hf1_w, hval1_w, hval2_w, hne_pair] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat]
            let sh (t : PTm r) : PTm (r + 1) := Syn.subst (fun i => var i.succ) t
            let ΔA := lt (var 0) (sh S1) :: Δne.map Fm.shift
            have hpm := pairPrimaryMulZB_val (Δ := ΔA) (sh p1) (sh m1) (sh H1) (sh g1) (sh e1') (sh e2') (var 0)
            have hpairA_s : sh pairA = pairT (pairT (pairT (sh p1) (sh m1)) (pairT (sh H1) (sh g1))) (pairT (sh e1') (sh e2')) := by
              simp only [sh, pairA, subst_pairT]
            have hkill := primary_distinct_mul_zero (p := sh p1) (t := sh m1)
              (d₁ := expDegree (sh p1) (sh m1) (sh H1) (sh g1) (sh e1'))
              (H₁ := expLower (sh p1) (sh m1) (sh H1) (sh g1) (sh e1'))
              (d₂ := expDegree (sh p1) (sh m1) (sh H1) (sh g1) (sh e2'))
              (H₂ := expLower (sh p1) (sh m1) (sh H1) (sh g1) (sh e2'))
              (T := var 0)
              (by simpa only [sh, d1, He1, Fm.shift, subst_valid, subst_expDegree, subst_expLower] using hval1_w.andE₁)
              (by simpa only [sh, Fm.shift, subst_valid, subst_expDegree, subst_expLower] using hval2_w.andE₁)
              (by simpa only [sh, Fm.shift, subst_le, subst_one_local] using hf1_w.andE₂.andE₁)
              (by simpa only [sh, S1, subst_size] using hA)
              (by simpa only [sh, d1, He1, Fm.shift, neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_and, Fm.subst_eq, subst_expDegree, subst_expLower] using hne_pair)
            apply ZT.derive
            change ZT.toZ ΔA (pairPrimaryMulZB.val (var 0) (sh pairA)) = ZT.toZ ΔA (ZT.ofNat zero)
            rw [hpairA_s, ZT.toZ_eq hpm, ZT.toZ_eq hkill]
          rw [ZT.toZ_eq h0, ZT.toZ_ofNat, Q.mk_zero, map_zero]
        apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_eq (ZB3.cols_val (Γ := Δne) pairingInnerAB3 e2' S1 (pairT w1 e1')),
          ZT.toZ_eq hsc_A.wk, ZT.toZ_mul, hA0, ZT.toZ_mul, ZT.toZ_eq hfv.wk]
        simp only [ZT.toZ_mul, ZT.toZ_ofNat]
        rw [natEq (eqb_of_ne Prf.hyp0), Q.mk_zero, map_zero]
        ring
    -- Apply he2_eq termwise over e₂ < M using ZB.toZ_sum_scale
    let lhsScaled : ZB :=
      let w0 := var 1; let l0 := fstT w0; let r0 := sndT w0
      let p0 := fstT (fstT l0); let m0 := sndT (fstT l0)
      let M0 := wordSize p0 m0; let S0 := size p0 m0 m0
      let v := ZB.val pairingInnerAB3.cols (var 0) (pairT S0 (pairT (fstT r0) (sndT r0)))
      let mZ := ZT.ofNat M0
      ⟨mZ.pos * v.pos + mZ.neg * v.neg, mZ.pos * v.neg + mZ.neg * v.pos⟩
    have hL_sc : ZT.toZ Δ (ZT.ofNat M) * ZT.toZ Δ (pairingInnerAB3.cols.sum M (pairT S (pairT w e₁))) =
        ZT.toZ Δ (constK * fiberZB.sum M zF) := by
      rw [ZT.toZ_mul]
      have hsc_left : ZT.toZ Δ (ZT.ofNat M) * ZT.toZ Δ (pairingInnerAB3.cols.sum M (pairT S (pairT w e₁))) =
          ZT.toZ Δ (lhsScaled.sum M (pairT (pairT (pairT p m) (pairT H g)) (pairT w e₁))) := by
        symm
        refine ZB.toZ_sum_scale lhsScaled pairingInnerAB3.cols (ZT.ofNat M) M _ _ ?_
        ipra_enter [_he₂] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
        let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
        let Δe := lt (var 0) (sh M) :: Δ.map Fm.shift
        let zL := pairT (pairT (pairT (sh p) (sh m)) (pairT (sh H) (sh g))) (pairT (sh w) (sh e₁))
        have hM_eq : Δe ⊢[PRAAx] wordSize (fstT (fstT (fstT zL))) (sndT (fstT (fstT zL))) ≐ sh M := by
          have hp' : Δe ⊢[PRAAx] fstT (fstT (fstT zL)) ≐ sh p :=
            (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
          have hm' : Δe ⊢[PRAAx] sndT (fstT (fstT zL)) ≐ sh m :=
            (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
          have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
          rw [hM_s]
          ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp', hm'] using [subst_wordSize]
        have hS_eq : Δe ⊢[PRAAx] size (fstT (fstT (fstT zL))) (sndT (fstT (fstT zL))) (sndT (fstT (fstT zL))) ≐ sh S := by
          have hp' : Δe ⊢[PRAAx] fstT (fstT (fstT zL)) ≐ sh p :=
            (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
          have hm' : Δe ⊢[PRAAx] sndT (fstT (fstT zL)) ≐ sh m :=
            (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
          have hS_s : sh S = size (sh p) (sh m) (sh m) := subst_size (fun i => var i.succ) p m m
          rw [hS_s]
          ipra_congr (size (var 0) (var 1) (var 1) : PTm 2) with [hp', hm'] using [subst_size]
        have hr_eq : Δe ⊢[PRAAx] pairT (fstT (sndT zL)) (sndT (sndT zL)) ≐ pairT (sh w) (sh e₁) :=
          congrPairT ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
            ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
        have hpos := congrInst2 pairingInnerAB3.cols.pos (.eqRefl (var 0)) (congrPairT hS_eq hr_eq)
        have hneg := congrInst2 pairingInnerAB3.cols.neg (.eqRefl (var 0)) (congrPairT hS_eq hr_eq)
        apply ZT.derive
        rw [ZT.toZ_mul]
        change ZT.toZ Δe (ZT.mk (Syn.subst ![var 0, zL] lhsScaled.pos) (Syn.subst ![var 0, zL] lhsScaled.neg)) = _
        simp only [lhsScaled, PTm.subst_mul, PTm.subst_add, PTm.subst_zero, ZT.ofNat, ZB.val,
          subst_wordSize, subst_size, subst_pairT, subst_fstT, subst_sndT, subst_inst2,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ,
          natEq hM_eq, natEq hpos, natEq hneg, Q.mk_mul, Q.mk_add, Q.mk_zero, map_mul, map_add, map_zero]
        ring
      rw [hsc_left]
      refine ZB.toZ_sum_scale lhsScaled fiberZB constK M _ zF ?_
      ipra_enter [_he₂] with [hf, hg] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
      let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
      let Δe := lt (var 0) (sh M) :: Δ.map Fm.shift
      have hterm := he2_eq (Δr := Δe) (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c) (sh e₁) (var 0)
        hf hg
      have hlhs_at : Δe ⊢[PRAAx] ZT.eq
          (lhsScaled.val (var 0) (pairT (pairT (pairT (sh p) (sh m)) (pairT (sh H) (sh g))) (pairT (sh w) (sh e₁))))
          (ZT.ofNat (wordSize (sh p) (sh m)) * pairingInnerAB3.cols.val (var 0)
            (pairT (size (sh p) (sh m) (sh m)) (pairT (pairSumData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c)) (sh e₁)))) := by
        let zL := pairT (pairT (pairT (sh p) (sh m)) (pairT (sh H) (sh g))) (pairT (sh w) (sh e₁))
        have hp' : Δe ⊢[PRAAx] fstT (fstT (fstT zL)) ≐ sh p :=
          (congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
        have hm' : Δe ⊢[PRAAx] sndT (fstT (fstT zL)) ≐ sh m :=
          (congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
        have hM_eq : Δe ⊢[PRAAx] wordSize (fstT (fstT (fstT zL))) (sndT (fstT (fstT zL))) ≐ wordSize (sh p) (sh m) := by
          ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp', hm'] using [subst_wordSize]
        have hS_eq : Δe ⊢[PRAAx] size (fstT (fstT (fstT zL))) (sndT (fstT (fstT zL))) (sndT (fstT (fstT zL))) ≐ size (sh p) (sh m) (sh m) := by
          ipra_congr (size (var 0) (var 1) (var 1) : PTm 2) with [hp', hm'] using [subst_size]
        have hw_s : sh w = pairSumData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c) :=
          subst_pairSumData (fun i => var i.succ) p m H g b b' c
        have hr_eq : Δe ⊢[PRAAx] pairT (fstT (sndT zL)) (sndT (sndT zL)) ≐
            pairT (pairSumData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c)) (sh e₁) := by
          rw [← hw_s]
          exact congrPairT ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
            ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
        have hpos := congrInst2 pairingInnerAB3.cols.pos (.eqRefl (var 0)) (congrPairT hS_eq hr_eq)
        have hneg := congrInst2 pairingInnerAB3.cols.neg (.eqRefl (var 0)) (congrPairT hS_eq hr_eq)
        apply ZT.derive
        rw [ZT.toZ_mul]
        change ZT.toZ Δe (ZT.mk (Syn.subst ![var 0, zL] lhsScaled.pos) (Syn.subst ![var 0, zL] lhsScaled.neg)) = _
        simp only [lhsScaled, PTm.subst_mul, PTm.subst_add, PTm.subst_zero, ZT.ofNat, ZB.val,
          subst_wordSize, subst_size, subst_pairT, subst_fstT, subst_sndT, subst_inst2,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ,
          natEq hM_eq, natEq hpos, natEq hneg, Q.mk_mul, Q.mk_add, Q.mk_zero, map_mul, map_add, map_zero]
        ring
      have hzF_s : Syn.subst (fun i => var i.succ) zF = pairT (pairT (sh p) (sh m)) (pairT (pairT (sh H) (sh g))
          (pairT (sh e₁) (pairT (pairT (wordSize (sh p) (sh m)) (sh c)) (pairT (pairT (sh b) (sh b')) (sh e₁))))) := by
        simp only [sh, zF, yHit, M, subst_pairT, subst_wordSize]
      have hK_s : ZT.subst (fun i => var i.succ) constK = ZT.ofNat (glOrder (sh p) (sh m)) * ZT.ofNat (quo (sh m) (expDegree (sh p) (sh m) (sh H) (sh g) (sh e₁))) := by
        simp only [sh, constK, q, d, quo, ZT.subst_mul, ZT.subst_ofNat, subst_glOrder, subst_ap2, subst_expDegree]
      apply ZT.derive
      rw [ZT.toZ_eq hlhs_at, hzF_s, hK_s, ZT.toZ_eq hterm]
    simpa only [constK, ZT.toZ_mul] using hL_sc
  -- Step 3: apply expLabel_sum_over_fiber, periodic_orbit_sum_mul, and rewrite d * q = m
  have hfib := expLabel_sum_over_fiber hitE2ZB (p := p) (m := m) (H := H) (g := g) (e₁ := e₁) (y := yHit) hf hg he₁
  have hper := periodic_orbit_sum_mul hitE2ZB (M := M) (p := p) (e₁ := e₁) (d := d) (q := q) (y := yHit)
    hM (expLabel_period hf hg he₁)
  have hper_m : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat q * orbZB.sum d zO) (orbZB.sum m zO) := by
    have hcongr : Δ ⊢[PRAAx] ZT.eq (orbZB.sum (d * q) zO) (orbZB.sum m zO) := by
      ipra_rw [hdq] using [ZT.subst_eq, ZB.subst_sum]
      exact zt_eq_refl
    exact zt_eq_trans hper hcongr
  -- Step 4: identify orbZB.sum m zO with frobHitRowB3.rows.val e₁ (pairT m w)
  have horb_eq : ZT.toZ Δ (orbZB.sum m zO) = ZT.toZ Δ (frobHitRowB3.rows.val e₁ (pairT m w)) := by
    rw [ZT.toZ_eq (ZB3.rows_val (Γ := Δ) frobHitRowB3 e₁ m w)]
    refine ZB.toZ_sum_congr orbZB frobHitRowB3.rowBody zO (pairT e₁ w) m ?_
    ipra_enter [_hh] with [hM] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let sh (t : PTm k) : PTm (k + 1) := Syn.subst (fun i => var i.succ) t
    let Δh := lt (var 0) (sh m) :: Δ.map Fm.shift
    have hzO_s : sh zO = pairT (pairT (sh p) (sh M)) (pairT (sh e₁) (sh yHit)) := by
      simp only [sh, zO, subst_pairT]
    have hrb := ZB3.rowBody_val (Γ := Δh) frobHitRowB3 (sh e₁) (var 0) (sh w)
    have hw_s : sh w = pairSumData (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c) :=
      subst_pairSumData (fun i => var i.succ) p m H g b b' c
    have hfv := frobHitRowB3_val (Δ := Δh) (sh p) (sh m) (sh H) (sh g) (sh b) (sh b') (sh c) (sh e₁) (var 0)
    have hhit := hitE2ZB_val (Δ := Δh) (sh M) (sh c) (sh b) (sh b') (sh e₁)
      (rem (sh e₁ * pw (sh p) (var 0)) (sh M))
    have hdil := hitDiff_eq_dilate_modSub (Δ := Δh) (M := sh M) (p := sh p)
      (b := sh b) (b' := sh b') (e₁ := sh e₁) (h := var 0) hM
    have hidx : Δh ⊢[PRAAx]
        rem (fstT (sndT (sh zO)) * pw (fstT (fstT (sh zO))) (var 0)) (sndT (fstT (sh zO))) ≐
        rem (sh e₁ * pw (sh p) (var 0)) (sh M) := by
      rw [hzO_s]
      exact congrAp2 remF
        (congrMul ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
          (congrPw ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)) (.eqRefl _)))
        ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
    have hy_eq : Δh ⊢[PRAAx] sndT (sndT (sh zO)) ≐ sh yHit := by
      rw [hzO_s]; exact (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
    have hp_eq := congrInst2 hitE2ZB.pos hidx hy_eq
    have hn_eq := congrInst2 hitE2ZB.neg hidx hy_eq
    have horb_v : Δh ⊢[PRAAx] ZT.eq (orbZB.val (var 0) (sh zO))
        (hitE2ZB.val (rem (sh e₁ * pw (sh p) (var 0)) (sh M)) (sh yHit)) := by
      apply ZT.derive
      change ZT.toZ Δh (ZT.mk (Syn.subst ![var 0, sh zO] orbZB.pos) (Syn.subst ![var 0, sh zO] orbZB.neg)) = _
      simp only [orbZB, subst_inst2, subst_rem, PTm.subst_mul, subst_pw_local,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZB.val, ZT.toZ, natEq hp_eq, natEq hn_eq]
    have hyHit_s : sh yHit = pairT (pairT (sh M) (sh c)) (pairT (pairT (sh b) (sh b')) (sh e₁)) := by
      simp only [sh, yHit, subst_pairT]
    have hM_s : sh M = wordSize (sh p) (sh m) := subst_wordSize (fun i => var i.succ) p m
    apply ZT.derive
    change ZT.toZ Δh (orbZB.val (var 0) (sh zO)) = ZT.toZ Δh (frobHitRowB3.rowBody.val (var 0) (pairT (sh e₁) (sh w)))
    rw [ZT.toZ_eq horb_v, hyHit_s, ZT.toZ_eq hhit, ZT.toZ_ofNat, natEq (congrEqb hdil (.eqRefl (sh c))),
      ZT.toZ_eq hrb, hw_s, ZT.toZ_eq hfv, ZT.toZ_ofNat, hM_s]
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_mul, hcol_eq, hswap, hcol_e2, ZT.toZ_mul,
    ZT.toZ_eq hfib]
  calc
    (ZT.toZ Δ (ZT.ofNat (glOrder p m)) * ZT.toZ Δ (ZT.ofNat q)) * ZT.toZ Δ (orbZB.sum d zO)
        = ZT.toZ Δ (ZT.ofNat (glOrder p m)) * (ZT.toZ Δ (ZT.ofNat q) * ZT.toZ Δ (orbZB.sum d zO)) := by ring
    _ = ZT.toZ Δ (ZT.ofNat (glOrder p m)) * ZT.toZ Δ (orbZB.sum m zO) := by
        rw [← ZT.toZ_mul, ZT.toZ_eq hper_m]
    _ = ZT.toZ Δ (ZT.ofNat (glOrder p m)) * ZT.toZ Δ (frobHitRowB3.rows.val e₁ (pairT m w)) := by
        rw [horb_eq]

/-- Top-level `ZB` scaling `pairingAB3.cols` by `wordSize p m`. -/
private def lhsColZB : ZB :=
  let ww := var 1; let l := fstT (fstT ww); let p0 := fstT (fstT l); let m0 := sndT (fstT l)
  let M0 := wordSize p0 m0; let S0 := size p0 m0 m0
  let v := ZB.val pairingAB3.cols (var 0) (pairT S0 (fstT ww))
  ⟨M0 * v.pos, M0 * v.neg⟩

private theorem lhsColZB_val {k : ℕ} {Δ : List (Fm PTm k)}
    (p m H g b b' c e₁ M S : PTm k) :
    let w := pairSumData p m H g b b' c
    Δ ⊢[PRAAx] ZT.eq (lhsColZB.val e₁ (pairT w (pairT M S)))
      (ZT.ofNat (wordSize p m) * pairingAB3.cols.val e₁ (pairT (size p m m) w)) := by
  intro w
  let zL := pairT w (pairT M S)
  have hw : Δ ⊢[PRAAx] fstT zL ≐ w := fst_pair w (pairT M S)
  have hp : Δ ⊢[PRAAx] fstT (fstT (fstT (fstT zL))) ≐ p :=
    (congrFst (congrFst (congrFst hw))).eqTrans
      ((congrFst (congrFst (fst_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hm : Δ ⊢[PRAAx] sndT (fstT (fstT (fstT zL))) ≐ m :=
    (congrSnd (congrFst (congrFst hw))).eqTrans
      ((congrSnd (congrFst (fst_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hM_eq : Δ ⊢[PRAAx] wordSize (fstT (fstT (fstT (fstT zL)))) (sndT (fstT (fstT (fstT zL)))) ≐ wordSize p m := by
    ipra_congr (wordSize (var 0) (var 1) : PTm 2) with [hp, hm] using [subst_wordSize]
  have hS_eq : Δ ⊢[PRAAx] size (fstT (fstT (fstT (fstT zL)))) (sndT (fstT (fstT (fstT zL)))) (sndT (fstT (fstT (fstT zL)))) ≐ size p m m := by
    ipra_congr (size (var 0) (var 1) (var 1) : PTm 2) with [hp, hm] using [subst_size]
  have hpos := congrInst2 pairingAB3.cols.pos (.eqRefl e₁) (congrPairT hS_eq hw)
  have hneg := congrInst2 pairingAB3.cols.neg (.eqRefl e₁) (congrPairT hS_eq hw)
  apply ZT.derive
  rw [ZT.toZ_mul]
  change ZT.toZ Δ (ZT.mk (Syn.subst ![e₁, zL] lhsColZB.pos) (Syn.subst ![e₁, zL] lhsColZB.neg)) = _
  simp only [lhsColZB, PTm.subst_mul, subst_wordSize, subst_size, subst_pairT, subst_fstT,
    subst_sndT, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ZT.ofNat, ZB.val, ZT.toZ, natEq hM_eq, natEq hpos, natEq hneg, Q.mk_mul, Q.mk_zero, map_mul, map_zero]
  ring

/-- Exact single-block cyclic pairing sum formula:
`∑_{A ∈ M_m(𝔽_p)} tauVec(b, A) * conj(tauVec(b', A)) ≐ |GL_m(𝔽_p)| · frobShiftVec M p m b b'`. -/
theorem tauVec_cyclicPairingSum_eq_frobShiftVec {p m H g b b' : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g) :
    let M := wordSize p m
    Γ ⊢[PRAAx] cyclicPairingSum tauVecBody tauVecBody M (size p m m)
        (tauVecParam p m H g b) (tauVecParam p m H g b') ≐
      rationalScale M (natCode (glOrder p m)) (frobShiftVec M p m b b') := by
  intro M
  have hM : Γ ⊢[PRAAx] le one M :=
    wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  unfold cyclicPairingSum
  refine rationalVectorSum_eq_of_entries (cyclicPairingBody tauVecBody tauVecBody)
    M (size p m m) (pairT M (pairT (tauVecParam p m H g b) (tauVecParam p m H g b')))
    (rationalScale M (natCode (glOrder p m)) (frobShiftVec M p m b b')) ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hf, hg, hM] using [subst_lt, subst_entry, subst_rationalVectorSum,
    subst_pairT, subst_rationalScale, subst_natCode, subst_glOrder, subst_frobShiftVec,
    subst_tauVecParam, subst_size, subst_wordSize]
  let sh (t : PTm n) : PTm (n + 1) := Syn.subst (fun i => var i.succ) t
  let Δ := lt (var 0) (sh M) :: Γ.map Fm.shift
  let p' := sh p; let m' := sh m; let H' := sh H; let g' := sh g
  let b1 := sh b; let b2 := sh b'; let c : PTm (n + 1) := var 0
  let M' := wordSize p' m'; let S' := size p' m' m'
  let w' := pairSumData p' m' H' g' b1 b2 c
  have hM_eq : sh M = M' := subst_wordSize (fun i => var i.succ) p m
  have hS_eq : sh (size p m m) = S' := subst_size (fun i => var i.succ) p m m
  have hM' : Δ ⊢[PRAAx] le one M' := hM_eq ▸ hM
  have hc' : Δ ⊢[PRAAx] lt c M' := hM_eq ▸ hc
  -- Step 1: express coordinate c of cyclicPairingSum as ztToRat (pairingAB3.rows.sum S' (pairT M' w'))
  have hent := rationalVectorSum_entry_eq_ztToRat (Γ := Δ)
    (cyclicPairingBody tauVecBody tauVecBody) pairingAB3.rows
    (L := M') (N := S')
    (x := pairT M' (pairT (tauVecParam p' m' H' g' b1) (tauVecParam p' m' H' g' b2)))
    (y := pairT M' w') (c := c) hc' (by
      ipra_enter [hA] with [hc'] using [subst_lt, subst_entry, subst_inst2, subst_ztToRat, ZB.subst_val, subst_pairT]
      let sh2 (t : PTm (n + 1)) : PTm (n + 2) := Syn.subst (fun i => var i.succ) t
      let ΔA := lt (var 0) (sh2 S') :: Δ.map Fm.shift
      have hbody : ΔA ⊢[PRAAx]
          inst2 (cyclicPairingBody tauVecBody tauVecBody) (var 0)
            (pairT (sh2 M') (pairT (tauVecParam (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1))
              (tauVecParam (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b2)))) ≐
          rationalProduct (cyclicTensor (sh2 M')) (sh2 M')
            (tauVec (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (var 0))
            (cyclicConjugate (sh2 M') (tauVec (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b2) (var 0))) := by
        have h1 := tauVecBody_at (Γ := ΔA) (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (var 0)
        have h2 := tauVecBody_at (Γ := ΔA) (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b2) (var 0)
        let xp1 := tauVecParam (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1)
        let xp2 := tauVecParam (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b2)
        have hM2 : ΔA ⊢[PRAAx] fstT (pairT (sh2 M') (pairT xp1 xp2)) ≐ sh2 M' := fst_pair (sh2 M') (pairT xp1 xp2)
        have hx1 : ΔA ⊢[PRAAx] fstT (sndT (pairT (sh2 M') (pairT xp1 xp2))) ≐ xp1 :=
          (congrFst (snd_pair (sh2 M') (pairT xp1 xp2))).eqTrans (fst_pair xp1 xp2)
        have hx2 : ΔA ⊢[PRAAx] sndT (sndT (pairT (sh2 M') (pairT xp1 xp2))) ≐ xp2 :=
          (congrSnd (snd_pair (sh2 M') (pairT xp1 xp2))).eqTrans (snd_pair xp1 xp2)
        have hv1 := (congrInst2 tauVecBody (.eqRefl (var 0)) hx1).eqTrans h1
        have hv2 := (congrInst2 tauVecBody (.eqRefl (var 0)) hx2).eqTrans h2
        change ΔA ⊢[PRAAx] Syn.subst ![var 0, pairT (sh2 M') (pairT xp1 xp2)] (cyclicPairingBody tauVecBody tauVecBody) ≐ _
        simp only [cyclicPairingBody, subst_rationalProduct, subst_cyclicTensor,
          subst_cyclicConjugate, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (cyclicConjugate (var 0) (var 2)) : PTm 3)
          with [hM2, hv1, hv2] using [subst_rationalProduct, subst_cyclicTensor, subst_cyclicConjugate]
      have hM2_s : sh2 M' = wordSize (sh2 p') (sh2 m') := subst_wordSize (fun i => var i.succ) p' m'
      have hpc := tauVec_prod_conjugate_at (Γ := ΔA)
        (p := sh2 p') (m := sh2 m') (H := sh2 H') (g := sh2 g')
        (b := sh2 b1) (b' := sh2 b2) (A := var 0) (c := sh2 c) (hM2_s ▸ hc')
      have hrow : ΔA ⊢[PRAAx] ZT.eq
          (pairingAB3.rows.val (var 0) (pairT (sh2 M') (sh2 w')))
          (pairCoordTermZB.rows.sum (sh2 M') (pairT (sh2 M')
            (pairProdData (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (sh2 b2) (var 0) (sh2 c)))) := by
        have hr := ZB3.rows_val (Γ := ΔA) pairingAB3 (var 0) (sh2 M') (sh2 w')
        have hsc : ZT.toZ ΔA (pairingAB3.rowBody.sum (sh2 M') (pairT (var 0) (sh2 w'))) =
            ZT.toZ ΔA (pairCoordTermZB.rows.sum (sh2 M') (pairT (sh2 M')
              (pairProdData (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (sh2 b2) (var 0) (sh2 c)))) := by
          refine ZB.toZ_sum_congr pairingAB3.rowBody pairCoordTermZB.rows _ _ (sh2 M') ?_
          ipra_enter [_he₁] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
          let sh3 (t : PTm (n + 2)) : PTm (n + 3) := Syn.subst (fun i => var i.succ) t
          let Δ3 := lt (var 0) (sh3 (sh2 M')) :: ΔA.map Fm.shift
          have hrb := ZB3.rowBody_val (Γ := Δ3) pairingAB3 (sh3 (var 0)) (var 0) (sh3 (sh2 w'))
          have hpb := pairingAB3_val (Δ := Δ3) (sh3 (sh2 p')) (sh3 (sh2 m')) (sh3 (sh2 H'))
            (sh3 (sh2 g')) (sh3 (sh2 b1)) (sh3 (sh2 b2)) (sh3 (sh2 c)) (sh3 (var 0)) (var 0)
          have hw3 : sh3 (sh2 w') = pairSumData (sh3 (sh2 p')) (sh3 (sh2 m')) (sh3 (sh2 H'))
              (sh3 (sh2 g')) (sh3 (sh2 b1)) (sh3 (sh2 b2)) (sh3 (sh2 c)) := by
            simp only [sh3, sh2, w', subst_pairSumData]
          have hM3 : sh3 (sh2 M') = wordSize (sh3 (sh2 p')) (sh3 (sh2 m')) := by
            simp only [sh3, sh2, M', subst_wordSize]
          have hpd3 : sh3 (pairProdData (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (sh2 b2) (var 0) (sh2 c)) =
              pairProdData (sh3 (sh2 p')) (sh3 (sh2 m')) (sh3 (sh2 H')) (sh3 (sh2 g')) (sh3 (sh2 b1)) (sh3 (sh2 b2)) (sh3 (var 0)) (sh3 (sh2 c)) :=
            subst_pairProdData (fun i => var i.succ) _ _ _ _ _ _ _ _
          have hpb' : Δ3 ⊢[PRAAx] ZT.eq (ZB3.val pairingAB3 (sh3 (var 0)) (var 0) (sh3 (sh2 w')))
              (pairCoordTermZB.rows.val (var 0) (pairT (sh3 (sh2 M'))
                (pairProdData (sh3 (sh2 p')) (sh3 (sh2 m')) (sh3 (sh2 H')) (sh3 (sh2 g')) (sh3 (sh2 b1)) (sh3 (sh2 b2)) (sh3 (var 0)) (sh3 (sh2 c))))) := by
            rw [hw3, hM3]; exact hpb
          have hsh3_var : sh3 (var 0) = var 1 := by simp [sh3, Syn.subst_var]
          apply ZT.derive
          simpa only [hsh3_var, hpd3] using (ZT.toZ_eq hrb).trans (ZT.toZ_eq hpb')
        exact ZT.derive ((ZT.toZ_eq hr).trans hsc)
      rw [← hM2_s] at hpc
      exact (entry_congr hbody (.eqRefl (sh2 c))).eqTrans (hpc.eqTrans (ztToRat_congr (zt_eq_symm hrow))))
  -- Step 2: clear denominator M' by swapping A↔e₁, applying tauVec_fixed_e1_cleared, swapping e₁↔h
  have hclear : Δ ⊢[PRAAx] ZT.eq
      (ZT.ofNat M' * pairingAB3.rows.sum S' (pairT M' w'))
      (ZT.ofNat (glOrder p' m' * frobShiftSum M' p' m' b1 b2 c)) := by
    have hswap1 := ZB3.toZ_fubini (Γ := Δ) pairingAB3 S' M' w'
    have hsum_e1 : ZT.toZ Δ (ZT.ofNat M') * ZT.toZ Δ (pairingAB3.cols.sum M' (pairT S' w')) =
        ZT.toZ Δ (ZT.ofNat (glOrder p' m')) * ZT.toZ Δ (frobHitRowB3.rows.sum M' (pairT m' w')) := by
      have hL_sc : ZT.toZ Δ (ZT.ofNat M') * ZT.toZ Δ (pairingAB3.cols.sum M' (pairT S' w')) =
          ZT.toZ Δ (lhsColZB.sum M' (pairT w' (pairT M' S'))) := by
        symm
        refine ZB.toZ_sum_scale lhsColZB pairingAB3.cols (ZT.ofNat M') M' _ _ ?_
        ipra_enter [_he₁] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
        let sh2 (t : PTm (n + 1)) : PTm (n + 2) := Syn.subst (fun i => var i.succ) t
        let Δe := lt (var 0) (sh2 M') :: Δ.map Fm.shift
        have hM2_s : sh2 M' = wordSize (sh2 p') (sh2 m') := subst_wordSize (fun i => var i.succ) p' m'
        have hS2_s : sh2 S' = size (sh2 p') (sh2 m') (sh2 m') := subst_size (fun i => var i.succ) p' m' m'
        have hw2 : sh2 w' = pairSumData (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (sh2 b2) (sh2 c) :=
          subst_pairSumData (fun i => var i.succ) p' m' H' g' b1 b2 c
        have hv := lhsColZB_val (Δ := Δe) (sh2 p') (sh2 m') (sh2 H') (sh2 g')
          (sh2 b1) (sh2 b2) (sh2 c) (var 0) (sh2 M') (sh2 S')
        rw [← hw2, ← hM2_s, ← hS2_s] at hv
        apply ZT.derive
        simpa only [ZT.subst_ofNat] using ZT.toZ_eq hv
      rw [hL_sc]
      refine ZB.toZ_sum_scale lhsColZB frobHitRowB3.rows (ZT.ofNat (glOrder p' m')) M' _ (pairT m' w') ?_
      ipra_enter [he₁] with [hf, hg] using [ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_pairT]
      let sh2 (t : PTm (n + 1)) : PTm (n + 2) := Syn.subst (fun i => var i.succ) t
      let Δe := lt (var 0) (sh2 M') :: Δ.map Fm.shift
      have hM2_s : sh2 M' = wordSize (sh2 p') (sh2 m') := subst_wordSize (fun i => var i.succ) p' m'
      have hw2 : sh2 w' = pairSumData (sh2 p') (sh2 m') (sh2 H') (sh2 g') (sh2 b1) (sh2 b2) (sh2 c) :=
        subst_pairSumData (fun i => var i.succ) p' m' H' g' b1 b2 c
      have hfix := tauVec_fixed_e1_cleared (Δ := Δe)
        (p := sh2 p') (m := sh2 m') (H := sh2 H') (g := sh2 g')
        (b := sh2 b1) (b' := sh2 b2) (c := sh2 c) (e₁ := var 0)
        (by simpa only [sh2, p', m', H', subst_valid] using hf)
        (by simpa only [sh2, p', m', H', g', subst_generator] using hg)
        (hM2_s ▸ he₁)
      have hv := lhsColZB_val (Δ := Δe) (sh2 p') (sh2 m') (sh2 H') (sh2 g')
        (sh2 b1) (sh2 b2) (sh2 c) (var 0) (sh2 M') (sh2 S')
      apply ZT.derive
      have hgl_s : ZT.subst (fun i => var i.succ) (ZT.ofNat (glOrder p' m')) =
          ZT.ofNat (glOrder (sh2 p') (sh2 m')) := by
        simp only [sh2, ZT.subst_ofNat, subst_glOrder]
      rw [← hw2] at hv hfix
      simpa only [hgl_s] using (ZT.toZ_eq hv).trans (ZT.toZ_eq hfix)
    have hswap2 := ZB3.toZ_fubini (Γ := Δ) frobHitRowB3 M' m' w'
    have hcols_eq : ZT.toZ Δ (frobHitRowB3.cols.sum m' (pairT M' w')) =
        ZT.toZ Δ (ZT.ofNat (frobShiftSum M' p' m' b1 b2 c)) := by
      unfold frobShiftSum
      rw [← ZT.toZ_eq (zt_sum_eq_ofNat_sum frobShiftSumBody m' (pairT (pairT M' p') (pairT (pairT b1 b2) c)))]
      refine ZB.toZ_sum_congr frobHitRowB3.cols ⟨frobShiftSumBody, zero⟩ (pairT M' w') _ m' ?_
      ipra_enter [_hh] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
      let sh2 (t : PTm (n + 1)) : PTm (n + 2) := Syn.subst (fun i => var i.succ) t
      let Δh := lt (var 0) (sh2 m') :: Δ.map Fm.shift
      have hcol_v := ZB3.cols_val (Γ := Δh) frobHitRowB3 (var 0) (sh2 M') (sh2 w')
      have hinner : ZT.toZ Δh (frobHitRowB3.colBody.sum (sh2 M') (pairT (var 0) (sh2 w'))) =
          ZT.toZ Δh (ZT.ofNat (cyclicHitCount (sh2 M') (modSub (sh2 M') (sh2 b1) (sh2 b2 * pw (sh2 p') (var 0))) (sh2 c))) := by
        unfold cyclicHitCount
        rw [← ZT.toZ_eq (zt_sum_eq_ofNat_sum cyclicHitBody (sh2 M')
          (pairT (modSub (sh2 M') (sh2 b1) (sh2 b2 * pw (sh2 p') (var 0))) (pairT (sh2 M') (sh2 c))))]
        refine ZB.toZ_sum_congr frobHitRowB3.colBody ⟨cyclicHitBody, zero⟩ _ _ (sh2 M') ?_
        ipra_enter [_he₁] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
        let sh3 (t : PTm (n + 2)) : PTm (n + 3) := Syn.subst (fun i => var i.succ) t
        let Δ3 := lt (var 0) (sh3 (sh2 M')) :: Δh.map Fm.shift
        have hcb := ZB3.colBody_val (Γ := Δ3) frobHitRowB3 (var 0) (sh3 (var 0)) (sh3 (sh2 w'))
        have hfv := frobHitRowB3_val (Δ := Δ3) (sh3 (sh2 p')) (sh3 (sh2 m')) (sh3 (sh2 H'))
          (sh3 (sh2 g')) (sh3 (sh2 b1)) (sh3 (sh2 b2)) (sh3 (sh2 c)) (var 0) (sh3 (var 0))
        have hch := cyclicHitBody_at (Γ := Δ3) (var 0)
          (modSub (sh3 (sh2 M')) (sh3 (sh2 b1)) (sh3 (sh2 b2) * pw (sh3 (sh2 p')) (sh3 (var 0))))
          (sh3 (sh2 M')) (sh3 (sh2 c))
        have hw3 : sh3 (sh2 w') = pairSumData (sh3 (sh2 p')) (sh3 (sh2 m')) (sh3 (sh2 H'))
            (sh3 (sh2 g')) (sh3 (sh2 b1)) (sh3 (sh2 b2)) (sh3 (sh2 c)) := by
          simp only [sh3, sh2, w', subst_pairSumData]
        have hM3 : sh3 (sh2 M') = wordSize (sh3 (sh2 p')) (sh3 (sh2 m')) := by
          simp only [sh3, sh2, M', subst_wordSize]
        have hsh3_var : sh3 (var 0) = var 1 := by simp [sh3, Syn.subst_var]
        have hch' : Δ3 ⊢[PRAAx] inst2 cyclicHitBody (var 0)
            (pairT (modSub (sh3 (sh2 M')) (sh3 (sh2 b1)) (sh3 (sh2 b2) * pw (sh3 (sh2 p')) (var 1)))
              (pairT (sh3 (sh2 M')) (sh3 (sh2 c)))) ≐
            eqb (rem (var 0 * modSub (sh3 (sh2 M')) (sh3 (sh2 b1)) (sh3 (sh2 b2) * pw (sh3 (sh2 p')) (var 1)))
              (sh3 (sh2 M'))) (sh3 (sh2 c)) := by
          simpa only [hsh3_var] using hch
        apply ZT.derive
        have hgoal : ZT.toZ Δ3 (frobHitRowB3.colBody.val (var 0) (pairT (var 1) (sh3 (sh2 w')))) =
            ZT.toZ Δ3 (ZT.ofNat (eqb (rem (var 0 * modSub (sh3 (sh2 M')) (sh3 (sh2 b1)) (sh3 (sh2 b2) * pw (sh3 (sh2 p')) (var 1)))
              (sh3 (sh2 M'))) (sh3 (sh2 c)))) := by
          have hfv' := ZT.toZ_eq hfv
          rw [← hw3, ← hM3] at hfv'
          have hcb' := ZT.toZ_eq hcb
          rw [hsh3_var] at hcb'
          exact hcb'.trans (by simpa only [hsh3_var] using hfv')
        rw [hgoal, ZT.toZ_ofNat]
        change Groth.ι (Q.mk Δ3 (eqb (rem (var 0 * modSub (sh3 (sh2 M')) (sh3 (sh2 b1)) (sh3 (sh2 b2) * pw (sh3 (sh2 p')) (var 1)))
          (sh3 (sh2 M'))) (sh3 (sh2 c)))) =
          Groth.ι (Q.mk Δ3 (inst2 cyclicHitBody (var 0)
            (pairT (modSub (sh3 (sh2 M')) (sh3 (sh2 b1)) (sh3 (sh2 b2) * pw (sh3 (sh2 p')) (var 1)))
              (pairT (sh3 (sh2 M')) (sh3 (sh2 c)))))) -
          Groth.ι (Q.mk Δ3 (inst2 (zero : PTm 2) (var 0) _))
        rw [natEq hch', show inst2 (zero : PTm 2) (var 0) _ = zero by simp [inst2], Q.mk_zero, map_zero]
        ring
      have hfss := frobShiftSumBody_at (Γ := Δh) (sh2 M') (sh2 p') (sh2 b1) (sh2 b2) (sh2 c) (var 0)
      apply ZT.derive
      have hlhs : ZT.toZ Δh (frobHitRowB3.cols.val (var 0) (pairT (sh2 M') (sh2 w'))) =
          Groth.ι (Q.mk Δh (cyclicHitCount (sh2 M') (modSub (sh2 M') (sh2 b1) (sh2 b2 * pw (sh2 p') (var 0))) (sh2 c))) := by
        rw [ZT.toZ_eq hcol_v, hinner, ZT.toZ_ofNat]
      rw [hlhs]
      change _ = Groth.ι (Q.mk Δh (inst2 frobShiftSumBody (var 0)
          (pairT (pairT (sh2 M') (sh2 p')) (pairT (pairT (sh2 b1) (sh2 b2)) (sh2 c))))) -
        Groth.ι (Q.mk Δh (inst2 (zero : PTm 2) (var 0) _))
      rw [natEq hfss, show inst2 (zero : PTm 2) (var 0) _ = zero by simp [inst2], Q.mk_zero, map_zero]
      ring
    apply ZT.derive
    rw [ZT.toZ_mul, hswap1, hsum_e1, hswap2, hcols_eq, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat]
    simp only [Q.mk_mul, map_mul]
  -- Step 3: conclude via ztToRat_eq_mul_natCode_normalize, frobShiftVec_at, and rational_scale_at
  have hrat := ztToRat_eq_mul_natCode_normalize hM' hclear
  have hR := (rational_scale_at M' (natCode (glOrder p' m')) (frobShiftVec M' p' m' b1 b2) c hc').eqTrans
    (multiply_congr (.eqRefl _) (frobShiftVec_at M' p' m' b1 b2 c hc'))
  simpa only [sh, M', S', p', m', H', g', b1, b2, c, ← hM_eq, ← hS_eq] using
    hent.eqTrans (hrat.eqTrans hR.eqSymm)

/-- Master projected pairing identity for `tauVec` at period refinement `K ≥ 1`:
`E_{M*K} * embedVector M K (cyclicPairingSum tauVec tauVec M (size p m m) b b')`
`≐ (|GL_m(𝔽_p)| * frobMatchCount M p m b b') · E_{M*K}`. -/
theorem tauVec_embed_cyclicPairingSum_mul_projector {p m H g b b' K : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (hK : Γ ⊢[PRAAx] le one K) :
    let M := wordSize p m
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
        (embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
          (tauVecParam p m H g b) (tauVecParam p m H g b'))) ≐
      rationalScale (M * K) (natCode (glOrder p m * frobMatchCount M p m b b'))
        (rationalProjector (M * K)) := by
  intro M
  have hM : Γ ⊢[PRAAx] le one M :=
    wordSize_pos (LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf) hf.andE₂.andE₁
  have h1 := tauVec_cyclicPairingSum_eq_frobShiftVec (b := b) (b' := b') hf hg
  have h2 : Γ ⊢[PRAAx]
      embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
        (tauVecParam p m H g b) (tauVecParam p m H g b')) ≐
      rationalScale (M * K) (natCode (glOrder p m)) (embedVector M K (frobShiftVec M p m b b')) := by
    have hc : Γ ⊢[PRAAx]
        embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
          (tauVecParam p m H g b) (tauVecParam p m H g b')) ≐
        embedVector M K (rationalScale M (natCode (glOrder p m)) (frobShiftVec M p m b b')) := by
      ipra_congr (embedVector (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl M, .eqRefl K, h1] using [subst_embedVector]
    exact hc.eqTrans (embedVector_scale M K (natCode (glOrder p m)) (frobShiftVec M p m b b') hK)
  have h3 : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
        (embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
          (tauVecParam p m H g b) (tauVecParam p m H g b'))) ≐
      rationalScale (M * K) (natCode (glOrder p m))
        (rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
          (embedVector M K (frobShiftVec M p m b b'))) := by
    have hc : Γ ⊢[PRAAx]
        rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
          (embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
            (tauVecParam p m H g b) (tauVecParam p m H g b'))) ≐
        rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
          (rationalScale (M * K) (natCode (glOrder p m)) (embedVector M K (frobShiftVec M p m b b'))) := by
      ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl (M * K), .eqRefl (rationalProjector (M * K)), h2]
        using [subst_rationalProduct, subst_cyclicTensor]
    exact hc.eqTrans (cyclic_product_scale_right (M * K) (natCode (glOrder p m))
      (rationalProjector (M * K)) (embedVector M K (frobShiftVec M p m b b')))
  have h4 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode (glOrder p m))
        (rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
          (embedVector M K (frobShiftVec M p m b b'))) ≐
      rationalScale (M * K) (natCode (glOrder p m))
        (rationalScale (M * K) (natCode (frobMatchCount M p m b b')) (rationalProjector (M * K))) := by
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), .eqRefl (natCode (glOrder p m)),
        frobShiftVec_mul_projector (K := K) (p := p) (m := m) (b := b) (b' := b') hM hK]
      using [subst_rationalScale]
  have h5 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode (glOrder p m))
        (rationalScale (M * K) (natCode (frobMatchCount M p m b b')) (rationalProjector (M * K))) ≐
      rationalScale (M * K) (natCode (glOrder p m * frobMatchCount M p m b b'))
        (rationalProjector (M * K)) := by
    refine (rationalScale_mul_scale (M * K) _ _ _).eqTrans ?_
    ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (M * K), natCode_multiply (glOrder p m) (frobMatchCount M p m b b'),
        .eqRefl (rationalProjector (M * K))] using [subst_rationalScale]
  exact h3.eqTrans (h4.eqTrans h5)

/-- Same-orbit orthonormality for `tauVec`: when `b` has a full Frobenius orbit of length `m`
mod `M = p^m - 1` and `b ≡ b' · p^{h₀} (mod M)` for some `h₀ < m`, the projected cyclic pairing
equals `|GL_m(𝔽_p)| · E_{M*K}` (handling the `(p, m) = (2, 1)` edge case `M = 1`). -/
theorem tauVec_orthonormal_same_orbit {p m H g b b' h₀ K : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (hK : Γ ⊢[PRAAx] le one K)
    (hh₀ : Γ ⊢[PRAAx] lt h₀ m)
    (hmatch : Γ ⊢[PRAAx] rem b (wordSize p m) ≐ rem (b' * pw p h₀) (wordSize p m))
    (hfull : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (var 0 ≐ zero) ⟶
      neg (rem (Syn.shift b) (Syn.shift (wordSize p m)) ≐
        rem (Syn.shift b * pw (Syn.shift p) (var 0)) (Syn.shift (wordSize p m))))) :
    let M := wordSize p m
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
        (embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
          (tauVecParam p m H g b) (tauVecParam p m H g b'))) ≐
      rationalScale (M * K) (natCode (glOrder p m)) (rationalProjector (M * K)) := by
  intro M
  have hp2 : Γ ⊢[PRAAx] le two p := LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.base hf
  have hm1 : Γ ⊢[PRAAx] le one m := hf.andE₂.andE₁
  have hM1 : Γ ⊢[PRAAx] le one M := wordSize_pos hp2 hm1
  have hmc : Γ ⊢[PRAAx] frobMatchCount M p m b b' ≐ one := by
    refine .orE (lt_or_le M two) ?_ ?_
    · let Δ1 := (lt M two) :: Γ
      have hM_eq1 : Δ1 ⊢[PRAAx] M ≐ one := le_antisymm (le_of_lt_succ Prf.hyp0) hM1.wk
      have hm_eq1 : Δ1 ⊢[PRAAx] m ≐ one := by
        refine .orE (lt_or_le m two) (le_antisymm (le_of_lt_succ Prf.hyp0) hm1.wk.wk) ?_
        let Δ2 := (le two m) :: Δ1
        have hpw_ge4 : Δ2 ⊢[PRAAx] le (succ (succ one)) (pw p m) := by
          have hp_ge2 : Δ2 ⊢[PRAAx] le two p := hp2.wk.wk
          have hpw_mono : ∀ r : PTm n, Δ2 ⊢[PRAAx] le two r ⟶ le (succ (succ one)) (pw p r) := by
            intro r
            ipra_induct r using [Fm.subst_imp, subst_le, subst_pw_local, PTm.subst_succ, subst_one_local]
            · refine .impI (lt_irrefl zero _ (lt_of_lt_of_le (le_refl one) (le_trans one_le_two Prf.hyp0)))
            · ipra_step [ih] with [hp_ge2] using [Fm.subst_imp, subst_le, subst_pw_local, PTm.subst_succ, subst_one_local]
              ipra_scope j sh Δ0 shifting [p]
              refine .impI ?_
              let Δj := le two (succ j) :: Δ0
              have hle_j : Δj ⊢[PRAAx] le one j := le_of_lt_succ Prf.hyp0
              refine .orE (lt_or_le j two) ?_ ?_
              · have hj1 : (lt j two :: Δj) ⊢[PRAAx] j ≐ one :=
                  le_antisymm (le_of_lt_succ Prf.hyp0) hle_j.wk
                have hp2_ge : (lt j two :: Δj) ⊢[PRAAx] le (two * two) (p' * p') :=
                  LeanProofs.IPRA.Common.mul_le_mul hp_ge2.wk.wk hp_ge2.wk.wk
                have he1 : (lt j two :: Δj) ⊢[PRAAx] pw p' (succ j) ≐ p' * p' :=
                  (congrPw (.eqRefl p') (congrSucc hj1)).eqTrans
                    ((pw_succ p' one).eqTrans (congrMul
                      ((pw_succ p' zero).eqTrans ((congrMul (pw_zero p') (.eqRefl p')).eqTrans (one_mul p')))
                      (.eqRefl p')))
                have h34 : (lt j two :: Δj) ⊢[PRAAx] le (succ (succ one)) (two * two) := by
                  have h4 : (lt j two :: Δj) ⊢[PRAAx] two * two ≐ succ (succ (succ one)) := by
                    simp only [two, one]
                    exact (mul_succ _ _).eqTrans
                      ((congrAdd ((mul_succ _ _).eqTrans ((congrAdd (mul_zero _) (.eqRefl _)).eqTrans (zero_add _))) (.eqRefl _)).eqTrans
                        ((add_succ _ _).eqTrans (congrSucc ((add_succ _ _).eqTrans (congrSucc (add_zero _))))))
                  exact le_congr (.eqRefl _) h4.eqSymm (le_succ_self (succ (succ one)))
                exact le_trans h34 (le_congr (.eqRefl _) he1.eqSymm hp2_ge)
              · have hih' : (le two j :: Δj) ⊢[PRAAx] le (succ (succ one)) (pw p' j) :=
                  (Prf.wk (ψ := le two j) (Prf.wk (ψ := le two (succ j)) ih)).impE Prf.hyp0
                have h1 : (le two j :: Δj) ⊢[PRAAx] le one p' := le_trans one_le_two hp_ge2.wk.wk
                have hmul : (le two j :: Δj) ⊢[PRAAx] le (pw p' j * one) (pw p' j * p') :=
                  mul_le_mul_left _ h1
                exact le_trans hih' (le_congr (mul_one_right _) (pw_succ p' j).eqSymm hmul)
          exact (hpw_mono m).impE Prf.hyp0
        have hM_eq_pred : Δ2 ⊢[PRAAx] M ≐ pred (pw p m) := by
          have hpw_pos : Δ2 ⊢[PRAAx] le one (pw p m) :=
            le_trans one_le_two (le_trans (le_succ_self two) hpw_ge4)
          have hs : Δ2 ⊢[PRAAx] succ (pred (pw p m)) ≐ pw p m := (pos_of_one_le hpw_pos).eqSymm
          exact (congrMonus hs.eqSymm (.eqRefl one)).eqTrans
            ((monus_succ _ zero).eqTrans ((congrPred (monus_zero _)).eqTrans (pred_succ _)))
        have hM_ge2 : Δ2 ⊢[PRAAx] le two M := by
          have hs : Δ2 ⊢[PRAAx] succ (pred (pw p m)) ≐ pw p m :=
            (pos_of_one_le (le_trans one_le_two (le_trans (le_succ_self two) hpw_ge4))).eqSymm
          have hle_s : Δ2 ⊢[PRAAx] le (succ two) (succ (pred (pw p m))) :=
            le_congr (.eqRefl _) hs.eqSymm hpw_ge4
          exact le_congr (.eqRefl _) hM_eq_pred.eqSymm (le_of_lt_succ hle_s)
        exact lt_irrefl two _ (lt_of_le_of_lt hM_ge2 Prf.hyp0.wk)
      have hfm : Δ1 ⊢[PRAAx] frobMatchCount one p one b b' ≐ one := by
        unfold frobMatchCount
        refine (sum_succ' frobMatchBody zero _).eqTrans ?_
        refine (congrAdd (sum_zero _ _) (frobMatchBody_at one p b b' zero)).eqTrans ?_
        have hrem1 : ∀ x : PTm n, Δ1 ⊢[PRAAx] rem x one ≐ zero := fun x =>
          (div_mod_at (x := x) (.eqRefl one)).andE₂ |> fun hlt => le_antisymm (le_of_lt_succ hlt) (zero_le _)
        exact (zero_add _).eqTrans ((congrEqb (hrem1 b) (hrem1 (b' * pw p zero))).eqTrans (eqb_of_eq (.eqRefl zero)))
      ipra_rw [hM_eq1, hm_eq1] using [subst_frobMatchCount]
      exact hfm
    · exact frobMatchCount_eq_one_of_full_orbit hM1.wk hm1.wk
        (rem_pw_wordSize_eq_one hp2.wk hm1.wk Prf.hyp0) hh₀.wk hmatch.wk hfull.wk
  have h1 := tauVec_embed_cyclicPairingSum_mul_projector (K := K) (b := b) (b' := b') hf hg hK
  have hmul : Γ ⊢[PRAAx] glOrder p m * frobMatchCount M p m b b' ≐ glOrder p m :=
    (congrMul (.eqRefl _) hmc).eqTrans (mul_one_right _)
  exact h1.eqTrans (by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl (M * K), hmul, .eqRefl (rationalProjector (M * K))]
      using [subst_rationalScale, subst_natCode])

/-- Distinct-orbit orthogonality for `tauVec`: when no Frobenius shift `h < m` sends `b'` to
`b (mod M)`, the projected cyclic pairing vanishes identically modulo `E_{M*K}`. -/
theorem tauVec_orthogonal_diff_orbit {p m H g b b' K : PTm n}
    (hf : Γ ⊢[PRAAx] valid p m H) (hg : Γ ⊢[PRAAx] generator p m H g)
    (hK : Γ ⊢[PRAAx] le one K)
    (hne : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      neg (rem (Syn.shift b) (Syn.shift (wordSize p m)) ≐
        rem (Syn.shift b' * pw (Syn.shift p) (var 0)) (Syn.shift (wordSize p m))))) :
    let M := wordSize p m
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
        (embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
          (tauVecParam p m H g b) (tauVecParam p m H g b'))) ≐
      rationalZero (M * K) := by
  intro M
  have hmc : Γ ⊢[PRAAx] frobMatchCount M p m b b' ≐ zero := frobMatchCount_eq_zero_of_all_ne hne
  have h1 := tauVec_embed_cyclicPairingSum_mul_projector (K := K) (b := b) (b' := b') hf hg hK
  have hmul : Γ ⊢[PRAAx] glOrder p m * frobMatchCount M p m b b' ≐ zero :=
    (congrMul (.eqRefl _) hmc).eqTrans (mul_zero _)
  have h2 : Γ ⊢[PRAAx]
      rationalScale (M * K) (natCode (glOrder p m * frobMatchCount M p m b b'))
        (rationalProjector (M * K)) ≐
      rationalScale (M * K) (natCode zero) (rationalProjector (M * K)) := by
    ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
      with [.eqRefl (M * K), hmul, .eqRefl (rationalProjector (M * K))]
      using [subst_rationalScale, subst_natCode]
  exact h1.eqTrans (h2.eqTrans (rationalScale_zero_vec (M * K) (rationalProjector (M * K))))

/-- Canonical parameter-free `tauVec` using the least monic irreducible word of degree `m`
over `𝔽_p` and its canonical primitive generator. -/
def canonicalTauVec (p m b A : PTm n) : PTm n :=
  tauVec p m (firstMonicIrreducibleWord p m) (maximal p m (firstMonicIrreducibleWord p m)) b A

ipra_subst canonicalTauVec [subst_tauVec, subst_firstMonicIrreducibleWord, subst_maximal]

/-- Canonical packed parameter tuple for `tauVecBody`. -/
def canonicalTauParam (p m b : PTm n) : PTm n :=
  tauVecParam p m (firstMonicIrreducibleWord p m) (maximal p m (firstMonicIrreducibleWord p m)) b

ipra_subst canonicalTauParam [subst_tauVecParam, subst_firstMonicIrreducibleWord, subst_maximal]

/-- Existence of the canonical irreducible modulus and primitive generator for every prime `p`
and degree `m ≥ 1`. -/
theorem tauVec_canonical_exists {p m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valid p m (firstMonicIrreducibleWord p m) ⋏
      generator p m (firstMonicIrreducibleWord p m) (maximal p m (firstMonicIrreducibleWord p m)) :=
  let hv := first_valid hp hm
  .andI hv (cyclic hv)

/-- Parameter-free master projected pairing identity for `canonicalTauVec` assuming only
`prime p`, `le one m`, and `le one K`. -/
theorem canonicalTauVec_embed_cyclicPairingSum_mul_projector {p m b b' K : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hK : Γ ⊢[PRAAx] le one K) :
    let M := wordSize p m
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor (M * K)) (M * K) (rationalProjector (M * K))
        (embedVector M K (cyclicPairingSum tauVecBody tauVecBody M (size p m m)
          (canonicalTauParam p m b) (canonicalTauParam p m b'))) ≐
      rationalScale (M * K) (natCode (glOrder p m * frobMatchCount M p m b b'))
        (rationalProjector (M * K)) :=
  let hex := tauVec_canonical_exists hp hm
  tauVec_embed_cyclicPairingSum_mul_projector hex.andE₁ hex.andE₂ hK

end LeanProofs.IPRA.Algebra.FiniteFields.TauFunctions
