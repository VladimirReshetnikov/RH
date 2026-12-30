import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber
import IPRADerivations.Core.BindTactic
import IPRADerivations.Core.SumTactics

/-! # Period-refinement ring homomorphism for rational cyclic group algebras

Formalizes the canonical embedding `[a mod M] ↦ [a · F mod (M · F)]` from
`CyclicRing.Carrier Γ M` into `CyclicRing.Carrier Γ (M * F)`
(`single_place_packets.md`, §"Rational arithmetic for the packets", line 199):

- **Packed-vector operations** (`LeanProofs.IPRA.Algebra.FiniteAlgebra`):
  `embedVector`, `embedVector_at`, `embedVector_at_mul`, `embedVector_at_nonmul`,
  `embedVector_reduce`, `embedVector_congr_reduce`, `embedVector_zero`,
  `embedVector_basis`, `embedVector_basis_zero`, `embedVector_add`,
  `embedVector_scale`, `embedVector_product`, `embedVector_conjugate`,
  `embedVector_dilate`, `embedVector_comp`.
- **Cyclic-ring homomorphism** (`LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing`):
  `embedHom : Carrier Γ M →+* Carrier Γ (M * F)`, `of_embedVector`,
  `embedHom_scale`, `embedHom_adjoint`, `embedHom_dilation`.

Zero direct or transitive `GRH/` imports; zero `sorryAx`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub modSub_lt rem_add_modSub modSub_mod_left modSub_add_cancel)
open LeanProofs.IPRA.Analysis
open RationalArithmetic
  (add subst_add multiply subst_multiply recode subst_recode multiply_guard recode_guard)
open RationalAlgebra
  (add_congr add_associative multiply_congr positive_product)
open RationalDivision
  (add_zero_left add_zero_right add_recode_left add_recode_right
   multiply_zero_left multiply_one_left multiply_recode_right
   recode_eq_of_rationalEq rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalSignedInteger (natCode subst_natCode)
open RationalFiniteSum (sum subst_sum sum_well_formed)
open CyclicRing (reduce subst_reduce reduce_at times subst_times)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private cyclicConvRationalBody cyclicConvRationalBody_at from
  IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Elementary arithmetic and rational-sum helpers -/

private theorem subst_rem {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_quo {m k : ℕ} (σ : Fin m → PTm k) (a b : PTm m) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem pos_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  Common.pos_of_one_le ha

private theorem quo_rem_mul_right (a : PTm n) {F : PTm n} (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] (quo (a * F) F ≐ a) ⋏ (rem (a * F) F ≐ zero) :=
  div_mod_unique_at (pos_of_one_le hF)
    ((mul_comm a F).eqTrans (add_zero (F * a)).eqSymm) hF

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

private theorem lt_mul_right {a M F : PTm n}
    (ha : Γ ⊢[PRAAx] lt a M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] lt (a * F) (M * F) := by
  have h1 : Γ ⊢[PRAAx] succ a * F ≐ a * F + F := by ipra_ring
  have h2 : Γ ⊢[PRAAx] le (succ a * F) (M * F) := mul_le_mul_right F ha
  have h3 : Γ ⊢[PRAAx] le (a * F + one) (a * F + F) := add_le_add_left (a * F) hF
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) h3) (le_congr h1 (.eqRefl _) h2)

private theorem modSub_mul_scale (a b : PTm n) {M F : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] modSub (M * F) (a * F) (b * F) ≐ modSub M a b * F := by
  have hMp := pos_of_one_le hM
  have hMFp := pos_of_one_le (positive_product hM hF)
  have hrem_eq : Γ ⊢[PRAAx] rem (b * F + modSub M a b * F) (M * F) ≐ rem (a * F) (M * F) := by
    have h1 : Γ ⊢[PRAAx] rem (b * F + modSub M a b * F) (M * F) ≐
        rem ((b + modSub M a b) * F) (M * F) :=
      congrAp2 remF (add_mul b (modSub M a b) F).eqSymm (.eqRefl (M * F))
    have h2 := rem_mul_scale (b + modSub M a b) hM hF
    have h3 := congrMul (rem_add_modSub hMp a b) (.eqRefl F)
    have h4 := (rem_mul_scale a hM hF).eqSymm
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))
  have hlt : Γ ⊢[PRAAx] lt (modSub M a b * F) (M * F) :=
    lt_mul_right (modSub_lt hMp a b) hF
  have hcongr_mod : Γ ⊢[PRAAx] modSub (M * F) (rem (a * F) (M * F)) (b * F) ≐
      modSub (M * F) (rem (b * F + modSub M a b * F) (M * F)) (b * F) := by
    ipra_congr_app modSub [.eqRefl (M * F), hrem_eq.eqSymm, .eqRefl (b * F)] using [subst_modSub]
  exact (modSub_mod_left hMFp (a * F) (b * F)).eqSymm.eqTrans
    (hcongr_mod.eqTrans (modSub_add_cancel hMFp (b * F) (modSub M a b * F) hlt))

private theorem dvd_of_rem_eq_zero {a F : PTm n} (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] rem a F ≐ zero) :
    Γ ⊢[PRAAx] a ≐ F * quo a F :=
  (div_mod_at (x := a) (pos_of_one_le hF)).andE₁.eqTrans
    ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))

private theorem not_dvd_modSub_of_dvd_right {M F c j : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] lt c (M * F))
    (hj : Γ ⊢[PRAAx] rem j F ≐ zero)
    (hnc : Γ ⊢[PRAAx] neg (rem c F ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (modSub (M * F) c j) F ≐ zero) := by
  let k := modSub (M * F) c j
  refine .impI ?_
  have hFp : (rem k F ≐ zero) :: Γ ⊢[PRAAx] F ≐ succ (pred F) := pos_of_one_le hF.wk
  have hMFp : (rem k F ≐ zero) :: Γ ⊢[PRAAx] M * F ≐ succ (pred (M * F)) :=
    pos_of_one_le (positive_product hM.wk hF.wk)
  have hsum_rem : (rem k F ≐ zero) :: Γ ⊢[PRAAx] rem (j + k) (M * F) ≐ c :=
    (rem_add_modSub hMFp c j).eqTrans
      (Division.div_mod_of_lt hMFp hc.wk).andE₂
  have hdiv_eq : (rem k F ≐ zero) :: Γ ⊢[PRAAx] j + k ≐ (M * F) * quo (j + k) (M * F) + c :=
    (div_mod_at (x := j + k) hMFp).andE₁.eqTrans (congrAdd (.eqRefl _) hsum_rem)
  have hdl : (rem k F ≐ zero) :: Γ ⊢[PRAAx] dvd F (j + k) :=
    DiophantineNumberTheory.Coprime.dvd_add' hFp hj.wk Prf.hyp0
  have hdMF : (rem k F ≐ zero) :: Γ ⊢[PRAAx] dvd F ((M * F) * quo (j + k) (M * F)) :=
    DiophantineNumberTheory.Coprime.dvd_of_eq' hFp (w := M * quo (j + k) (M * F)) (by ipra_ring)
  have hrem_d : (rem k F ≐ zero) :: Γ ⊢[PRAAx] dvd F (c + (M * F) * quo (j + k) (M * F)) :=
    (congrAp2 remF ((add_comm c _).eqTrans hdiv_eq.eqSymm) (.eqRefl F)).eqTrans hdl
  have hdc : (rem k F ≐ zero) :: Γ ⊢[PRAAx] dvd F c :=
    DiophantineNumberTheory.Coprime.dvd_sub' hFp hrem_d hdMF
  exact hnc.wk.impE hdc

private theorem rational_sum_zero_of_all_zero (g : PTm 2) (N y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ scalarZero)) :
    Γ ⊢[PRAAx] sum g N y ≐ scalarZero := by
  ipra_induct_upto N using [subst_sum, subst_scalarZero]
  · exact RationalGaussianRealPart.rational_sum_zero g y
  · ipra_step [ih, hi] using [subst_sum, subst_scalarZero]
    have hlast : _ ⊢[PRAAx] inst2 g _ _ ≐ scalarZero := h.allOpen.wk2.impE hi
    exact (RationalFiniteSum.sum_succ g _ _).eqTrans
      ((add_congr ih hlast).eqTrans
        ((add_zero_left scalarZero).eqTrans
          (normalize_fixed_point scalarZero
            (RationalNormalForm.normalize_well_formed (ZT.ofNat zero) one (le_refl one)))))

private theorem rational_sum_split (g : PTm 2) (a b y : PTm n) :
    Γ ⊢[PRAAx] sum g (a + b) y ≐
      add (sum g a y) (sum (offB g) b (pairT a y)) := by
  ipra_induct b using [subst_sum, subst_add, subst_pairT]
  · have hz : Γ ⊢[PRAAx] sum (offB g) zero (pairT a y) ≐ scalarZero :=
      RationalGaussianRealPart.rational_sum_zero (offB g) (pairT a y)
    have wf : Γ ⊢[PRAAx] wellFormed (sum g a y) := sum_well_formed g a y
    have h0 : Γ ⊢[PRAAx] sum g (a + zero) y ≐ sum g a y := by
      ipra_congr_app (sum g) [LeanProofs.IPRA.add_zero a, .eqRefl y] using [subst_sum]
    exact h0.eqTrans
      ((normalize_fixed_point _ wf).eqSymm.eqTrans
        ((add_zero_right (sum g a y)).eqSymm.eqTrans (add_congr (.eqRefl _) hz.eqSymm)))
  · ipra_step [ih] using [subst_sum, subst_add, subst_pairT]
    ipra_scope b sh Δ shifting [a, y]
    have h1 : Δ ⊢[PRAAx] sum g (a' + succ b) y' ≐ sum g (succ (a' + b)) y' := by
      ipra_congr_app (sum g) [add_succ a' b, .eqRefl y'] using [subst_sum]
    have h2 : Δ ⊢[PRAAx] sum g (succ (a' + b)) y' ≐ add (sum g (a' + b) y') (inst2 g (a' + b) y') :=
      RationalFiniteSum.sum_succ (Γ := Δ) g (a' + b) y'
    have h3 := add_congr ih (inst2_offB_pair g b a' y').eqSymm
    have h4 := add_associative (Γ := Δ) (sum g a' y') (sum (offB g) b (pairT a' y'))
      (inst2 (offB g) b (pairT a' y'))
    have h5 := add_congr (.eqRefl (sum g a' y'))
      (RationalFiniteSum.sum_succ (Γ := Δ) (offB g) b (pairT a' y')).eqSymm
    exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))

private def scaledRatBody (g : PTm 2) : PTm 2 :=
  inst2 g (var 0 * fstT (var 1)) (sndT (var 1))

private theorem scaledRatBody_at (g : PTm 2) (k F y : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledRatBody g) k (pairT F y) ≐ inst2 g (k * F) y := by
  have h1 : Γ ⊢[PRAAx] k * fstT (pairT F y) ≐ k * F := congrMul (.eqRefl k) (fst_pair F y)
  have h2 : Γ ⊢[PRAAx] sndT (pairT F y) ≐ y := snd_pair F y
  have h0 : inst2 (scaledRatBody g) k (pairT F y) = inst2 g (k * fstT (pairT F y)) (sndT (pairT F y)) := by
    simp only [scaledRatBody, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
      PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h0]
  ipra_congr_app (inst2 g) [h1, h2] using [subst_inst2]

private def zeroOffMul (g : PTm 2) {m : ℕ} (F y M : PTm m) : Fm PTm m :=
  Fm.all (lt (var 0) (Syn.shift M * Syn.shift F) ⟶
    neg (rem (var 0) (Syn.shift F) ≐ zero) ⟶
    inst2 g (var 0) (Syn.shift y) ≐ scalarZero)

private theorem subst_zeroOffMul {m k : ℕ} (σ : Fin m → PTm k) (g : PTm 2) (F y M : PTm m) :
    (zeroOffMul g F y M).subst σ =
      zeroOffMul g (Syn.subst σ F) (Syn.subst σ y) (Syn.subst σ M) := by
  simp only [zeroOffMul, Fm.subst_all, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq,
    subst_lt, subst_rem, subst_inst2, subst_scalarZero, PTm.subst_zero, PTm.subst_mul,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem zeroOffMul_at {m : ℕ} {Δ : List (Fm PTm m)} {g : PTm 2} {F y M j : PTm m}
    (h : Δ ⊢[PRAAx] zeroOffMul g F y M) (hj : Δ ⊢[PRAAx] lt j (M * F))
    (hnd : Δ ⊢[PRAAx] neg (rem j F ≐ zero)) :
    Δ ⊢[PRAAx] inst2 g j y ≐ scalarZero := by
  have ha : Δ ⊢[PRAAx] lt j (M * F) ⟶ neg (rem j F ≐ zero) ⟶ inst2 g j y ≐ scalarZero := by
    simpa only [zeroOffMul, Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq,
      subst_lt, subst_rem, subst_inst2, subst_scalarZero, PTm.subst_zero, PTm.subst_mul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact (ha.impE hj).impE hnd

private theorem rational_sum_filter_mul (g : PTm 2) (M F y : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M * Syn.shift F) ⟶
      neg (rem (var 0) (Syn.shift F) ≐ zero) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ scalarZero)) :
    Γ ⊢[PRAAx] sum g (M * F) y ≐ sum (scaledRatBody g) M (pairT F y) := by
  change Γ ⊢[PRAAx] zeroOffMul g F y M at hz
  ipra_induct_upto M using [subst_sum, subst_pairT]
  · have h0 : Γ ⊢[PRAAx] sum g (zero * F) y ≐ sum g zero y := by
      ipra_congr_app (sum g) [zero_mul F, .eqRefl y] using [subst_sum]
    have hL := h0.eqTrans (RationalGaussianRealPart.rational_sum_zero g y)
    have hR := RationalGaussianRealPart.rational_sum_zero (Γ := Γ) (scaledRatBody g) (pairT F y)
    exact hL.eqTrans hR.eqSymm
  · ipra_step [ih, hm] with [hF, hz] using [subst_sum, subst_pairT, subst_zeroOffMul]
    ipra_scope m sh Δ₁ shifting [M, F, y]
    have hFp := pos_of_one_le hF
    have hsp := rational_sum_split (Γ := Δ₁) g (m * F') F' y'
    have htail : Δ₁ ⊢[PRAAx]
        sum (offB g) F' (pairT (m * F') y') ≐ recode (inst2 g (m * F') y') := by
      have hFsp : Δ₁ ⊢[PRAAx] F' ≐ one + pred F' :=
        hFp.eqTrans ((congrSucc (zero_add (pred F')).eqSymm).eqTrans (succ_add zero (pred F')).eqSymm)
      have ht1 : Δ₁ ⊢[PRAAx] sum (offB g) F' (pairT (m * F') y') ≐
          sum (offB g) (one + pred F') (pairT (m * F') y') := by
        ipra_congr_app (sum (offB g)) [hFsp, .eqRefl (pairT (m * F') y')] using [subst_sum]
      have ht2 := rational_sum_split (Γ := Δ₁) (offB g) one (pred F') (pairT (m * F') y')
      have hhead : Δ₁ ⊢[PRAAx] sum (offB g) one (pairT (m * F') y') ≐
          recode (inst2 g (m * F') y') := by
        have h1 := RationalFiniteSum.sum_succ (Γ := Δ₁) (offB g) zero (pairT (m * F') y')
        have h0 := RationalGaussianRealPart.rational_sum_zero (Γ := Δ₁) (offB g) (pairT (m * F') y')
        have hpt0 : Δ₁ ⊢[PRAAx] inst2 g (m * F' + zero) y' ≐ inst2 g (m * F') y' := by
          ipra_congr_app (inst2 g) [LeanProofs.IPRA.add_zero (m * F'), .eqRefl y'] using [subst_inst2]
        have hpt := (inst2_offB_pair g zero (m * F') y').eqTrans hpt0
        exact h1.eqTrans ((add_congr h0 hpt).eqTrans (add_zero_left _))
      have hrest : Δ₁ ⊢[PRAAx]
          sum (offB (offB g)) (pred F') (pairT one (pairT (m * F') y')) ≐ scalarZero := by
        refine rational_sum_zero_of_all_zero _ _ _ ?_
        ipra_enter [hr] with [hF, hz, hm, hFp] using
          [subst_inst2, subst_pairT, subst_zeroOffMul, subst_scalarZero]
        ipra_scope r sh₂ Δ₂ shifting [m, M', F', y']
        have hlt_F : Δ₂ ⊢[PRAAx] lt (succ r) F'' :=
          le_congr
            ((succ_add zero (succ r)).eqTrans (congrSucc (zero_add (succ r))))
            (((succ_add zero (pred F'')).eqTrans (congrSucc (zero_add (pred F'')))).eqTrans hFp.eqSymm)
            (add_le_add_left one hr)
        have hidx1 : Δ₂ ⊢[PRAAx] m' * F'' + succ (succ r) ≐ succ (m' * F'' + succ r) :=
          add_succ (m' * F'') (succ r)
        have hidx2 : Δ₂ ⊢[PRAAx] m' * F'' + F'' ≐ succ m' * F'' := by ipra_ring
        have hidx_lt : Δ₂ ⊢[PRAAx] lt (m' * F'' + succ r) (M'' * F'') :=
          le_trans (le_congr hidx1 hidx2 (add_le_add_left (m' * F'') hlt_F))
            (mul_le_mul_right F'' hm)
        have hrem_eq : Δ₂ ⊢[PRAAx] rem (m' * F'' + succ r) F'' ≐ succ r :=
          (div_mod_unique_at hFp
            (congrAdd (mul_comm m' F'') (.eqRefl (succ r))) hlt_F).andE₂
        have hnd : Δ₂ ⊢[PRAAx] neg (rem (m' * F'' + succ r) F'' ≐ zero) :=
          .impI (succ_ne_zero (hrem_eq.wk.eqSymm.eqTrans Prf.hyp0))
        have hadd_eq : Δ₂ ⊢[PRAAx] m' * F'' + (one + r) ≐ m' * F'' + succ r := by ipra_ring
        have hpt1 := inst2_offB_pair (Γ := Δ₂) (offB g) r one (pairT (m' * F'') y'')
        have hpt2 := inst2_offB_pair (Γ := Δ₂) g (one + r) (m' * F'') y''
        have hpt3 : Δ₂ ⊢[PRAAx] inst2 g (m' * F'' + (one + r)) y'' ≐
            inst2 g (m' * F'' + succ r) y'' := by
          ipra_congr_app (inst2 g) [hadd_eq, .eqRefl y''] using [subst_inst2]
        exact hpt1.eqTrans (hpt2.eqTrans (hpt3.eqTrans (zeroOffMul_at hz hidx_lt hnd)))
      have hrc := normalize_fixed_point (Γ := Δ₁) (recode (inst2 g (m * F') y')) (recode_guard _)
      exact ht1.eqTrans (ht2.eqTrans ((add_congr hhead hrest).eqTrans ((add_zero_right _).eqTrans hrc)))
    have hmul_eq : Δ₁ ⊢[PRAAx] succ m * F' ≐ m * F' + F' := by ipra_ring
    have hL : Δ₁ ⊢[PRAAx] sum g (succ m * F') y' ≐
        add (sum g (m * F') y') (inst2 g (m * F') y') := by
      have h1 : Δ₁ ⊢[PRAAx] sum g (succ m * F') y' ≐ sum g (m * F' + F') y' := by
        ipra_congr_app (sum g) [hmul_eq, .eqRefl y'] using [subst_sum]
      exact h1.eqTrans (hsp.eqTrans ((add_congr (.eqRefl _) htail).eqTrans (add_recode_right _ _)))
    have hR : Δ₁ ⊢[PRAAx] sum (scaledRatBody g) (succ m) (pairT F' y') ≐
        add (sum (scaledRatBody g) m (pairT F' y')) (inst2 g (m * F') y') :=
      (RationalFiniteSum.sum_succ (Γ := Δ₁) (scaledRatBody g) m (pairT F' y')).eqTrans
        (add_congr (.eqRefl _) (scaledRatBody_at g m F' y'))
    exact hL.eqTrans ((add_congr ih (.eqRefl _)).eqTrans hR.eqSymm)

/-! ## Period-refinement embedding on packed rational vectors -/

private def embedBody : PTm 2 :=
  multiply (natCode (eqb (rem (var 0) (fstT (var 1))) zero))
    (entry (sndT (var 1)) (quo (var 0) (fstT (var 1))))

/-- Embed a packed rational vector of width `M` into width `M * F` via `[a] ↦ [a * F]`,
placing `scalarZero` at coordinates not divisible by `F`. -/
def embedVector (M F X : PTm n) : PTm n :=
  sequence embedBody (M * F) (pairT F X)

ipra_subst embedVector [subst_sequence, subst_pairT]

/-- 1. Entrywise formula for `embedVector M F X` at any index `c < M * F`. -/
theorem embedVector_at (M F X c : PTm n) (hc : Γ ⊢[PRAAx] lt c (M * F)) :
    Γ ⊢[PRAAx] entry (embedVector M F X) c ≐
      multiply (natCode (eqb (rem c F) zero)) (entry X (quo c F)) := by
  refine (sequence_decode embedBody hc).eqTrans ?_
  ipra_eval [embedBody, subst_multiply, subst_natCode, subst_eqb, subst_rem, subst_entry, subst_quo]

/-- 2. At a multiple `a * F` (`a < M`, `1 ≤ F`), `embedVector M F X` reads `recode (entry X a)`. -/
theorem embedVector_at_mul (M F X a : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] entry (embedVector M F X) (a * F) ≐ recode (entry X a) := by
  have hc := lt_mul_right ha hF
  have hqr := quo_rem_mul_right a hF
  have h1 := embedVector_at M F X (a * F) hc
  have hmask : Γ ⊢[PRAAx] natCode (eqb (rem (a * F) F) zero) ≐ scalarOne :=
    RationalSignedInteger.natCode_congr (eqb_of_eq hqr.andE₂)
  exact h1.eqTrans
    ((multiply_congr hmask (entry_congr (.eqRefl X) hqr.andE₁)).eqTrans
      (multiply_one_left (entry X a)))

/-- 3. At any index `c < M * F` not divisible by `F`, `embedVector M F X` is `scalarZero`. -/
theorem embedVector_at_nonmul (M F X c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (M * F)) (hnd : Γ ⊢[PRAAx] neg (rem c F ≐ zero)) :
    Γ ⊢[PRAAx] entry (embedVector M F X) c ≐ scalarZero := by
  have hmask : Γ ⊢[PRAAx] natCode (eqb (rem c F) zero) ≐ scalarZero :=
    RationalSignedInteger.natCode_congr (eqb_of_ne hnd)
  exact (embedVector_at M F X c hc).eqTrans
    ((multiply_congr hmask (.eqRefl _)).eqTrans (multiply_zero_left _))

/-- 4. Every coordinate of `embedVector M F X` is already canonical (`wellFormed`), so
`reduce (M * F)` fixes it. -/
theorem embedVector_reduce (M F X : PTm n) :
    Γ ⊢[PRAAx] reduce (M * F) (embedVector M F X) ≐ embedVector M F X := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨vectorBody, _, rfl⟩ ⟨embedBody, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_reduce, subst_embedVector]
  ipra_scope c sh Δ shifting [M, F, X]
  have he := embedVector_at M' F' X' c hc
  have wf : Δ ⊢[PRAAx] wellFormed (entry (embedVector M' F' X') c) := by
    ipra_rw [he] using [RationalNormalForm.subst_wellFormed]
    exact multiply_guard _ _
  exact (reduce_at (embedVector M' F' X') hc).eqTrans (normalize_fixed_point _ wf)

/-- 5. `embedVector M F` respects `reduce M`-equivalence. -/
theorem embedVector_congr_reduce (M F : PTm n) {X Y : PTm n}
    (hF : Γ ⊢[PRAAx] le one F) (h : Γ ⊢[PRAAx] reduce M X ≐ reduce M Y) :
    Γ ⊢[PRAAx] embedVector M F X ≐ embedVector M F Y := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨embedBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hF, h] using [subst_embedVector, subst_reduce]
  ipra_scope c sh Δ shifting [M, F, X, Y]
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hF, h, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hrec_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx]
        recode (entry X' (quo c F')) ≐ recode (entry Y' (quo c F')) :=
      (reduce_at X' hq_lt).eqSymm.eqTrans
        ((entry_congr h (.eqRefl _)).eqTrans (reduce_at Y' hq_lt))
    exact (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' X' (quo c F') hF hq_lt).eqTrans
        (hrec_eq.eqTrans ((embedVector_at_mul M' F' Y' (quo c F') hF hq_lt).eqSymm.eqTrans
          (entry_congr (.eqRefl _) hc_eq.eqSymm))))
  · exact (embedVector_at_nonmul M' F' X' c hc hnd).eqTrans
      (embedVector_at_nonmul M' F' Y' c hc hnd).eqSymm

/-- 6. `embedVector` preserves `rationalZero`. -/
theorem embedVector_zero (M F : PTm n) :
    Γ ⊢[PRAAx] embedVector M F (rationalZero M) ≐ rationalZero (M * F) := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_embedVector, subst_rationalZero]
  ipra_scope c sh Δ shifting [M, F]
  have hF1 : Δ ⊢[PRAAx] le one F' := by
    refine .orE (zero_or_succ F') ?_ ?_
    · refine .botE _ (succ_ne_zero (le_antisymm ?_ (zero_le (succ c))))
      exact le_congr (.eqRefl (succ c)) ((congrMul (.eqRefl M') Prf.hyp0).eqTrans (mul_zero M')) hc.wk
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hF1, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF1 hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hrc := normalize_fixed_point (Γ := (rem c F' ≐ zero) :: Δ) scalarZero
      (RationalNormalForm.normalize_well_formed (ZT.ofNat zero) one (le_refl one))
    exact (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' (rationalZero M') (quo c F') hF1 hq_lt).eqTrans
        (((RationalDivision.recode_eq_of_rationalEq
            (rationalEq_of_eq (rational_zero_at M' (quo c F') hq_lt))).eqTrans hrc).eqTrans
          ((rational_zero_at (M' * F') c hc).eqSymm)))
  · exact (embedVector_at_nonmul M' F' (rationalZero M') c hc hnd).eqTrans
      (rational_zero_at (M' * F') c hc).eqSymm

/-- 7. `embedVector M F` maps basis vector `[a]` (`a < M`) to `[a * F]`. -/
theorem embedVector_basis (M F a : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] embedVector M F (rationalBasis M a) ≐ rationalBasis (M * F) (a * F) := by
  let _ := ha
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hF, ha] using [subst_embedVector, subst_rationalBasis]
  ipra_scope c sh Δ shifting [M, F, a]
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hF, ha, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hiff : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] eqb (quo c F') a' ≐ eqb c (a' * F') :=
      AnalyticNumberTheory.GcdFiber.eqb_iff
        (.impI (hc_eq.wk.eqTrans (congrMul Prf.hyp0 (.eqRefl F'))))
        (.impI (Combinatorics.BinomialIdentities.mul_cancel (pos_of_one_le hF.wk)
          ((mul_comm F' (quo c F')).eqTrans (hc_eq.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans (mul_comm a' F'))))))
    have hnat_wf : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] wellFormed (natCode (eqb c (a' * F'))) :=
      RationalNormalForm.normalize_well_formed _ one (le_refl one)
    exact (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' (rationalBasis M' a') (quo c F') hF hq_lt).eqTrans
        ((recode_eq_of_rationalEq (rationalEq_of_eq
            ((rational_basis_at M' a' (quo c F') hq_lt).eqTrans
              (RationalSignedInteger.natCode_congr hiff)))).eqTrans
          ((normalize_fixed_point _ hnat_wf).eqTrans
            (rational_basis_at (M' * F') (a' * F') c hc).eqSymm)))
  · have hne : (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx] neg (c ≐ a' * F') :=
      .impI (hnd.wk.impE
        ((congrAp2 remF Prf.hyp0 (.eqRefl F')).eqTrans (quo_rem_mul_right a' hF.wk).andE₂))
    exact (embedVector_at_nonmul M' F' (rationalBasis M' a') c hc hnd).eqTrans
      (((RationalSignedInteger.natCode_congr (eqb_of_ne hne)).eqSymm).eqTrans
        (rational_basis_at (M' * F') (a' * F') c hc).eqSymm)

/-- 8. `embedVector M F` preserves the multiplicative identity `[0]`. -/
theorem embedVector_basis_zero (M F : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M F (rationalBasis M zero) ≐ rationalBasis (M * F) zero := by
  refine (embedVector_basis M F zero hF hM).eqTrans ?_
  ipra_congr_app rationalBasis [.eqRefl (M * F), zero_mul F] using [subst_rationalBasis]

/-- 9. `embedVector M F` preserves vector addition. -/
theorem embedVector_add (M F X Y : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M F (rationalAdd M X Y) ≐
      rationalAdd (M * F) (embedVector M F X) (embedVector M F Y) := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hF] using [subst_embedVector, subst_rationalAdd]
  ipra_scope c sh Δ shifting [M, F, X, Y]
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hF, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hL := (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' (rationalAdd M' X' Y') (quo c F') hF hq_lt).eqTrans
        ((recode_eq_of_rationalEq (rationalEq_of_eq (rational_add_at M' X' Y' (quo c F') hq_lt))).eqTrans
          (normalize_fixed_point _ (RationalArithmetic.add_guard _ _))))
    have hRX := (entry_congr (.eqRefl _) hc_eq).eqTrans
      (embedVector_at_mul M' F' X' (quo c F') hF hq_lt)
    have hRY := (entry_congr (.eqRefl _) hc_eq).eqTrans
      (embedVector_at_mul M' F' Y' (quo c F') hF hq_lt)
    have hR := (rational_add_at (M' * F') _ _ c hc).eqTrans
      ((add_congr hRX hRY).eqTrans ((add_recode_left _ _).eqTrans (add_recode_right _ _)))
    exact hL.eqTrans hR.eqSymm
  · have hL := embedVector_at_nonmul M' F' (rationalAdd M' X' Y') c hc hnd
    have hR := (rational_add_at (M' * F') _ _ c hc).eqTrans
      ((add_congr (embedVector_at_nonmul M' F' X' c hc hnd)
          (embedVector_at_nonmul M' F' Y' c hc hnd)).eqTrans
        ((add_zero_left scalarZero).eqTrans
          (normalize_fixed_point scalarZero
            (RationalNormalForm.normalize_well_formed (ZT.ofNat zero) one (le_refl one)))))
    exact hL.eqTrans hR.eqSymm

/-- 10. `embedVector M F` preserves scalar multiplication. -/
theorem embedVector_scale (M F α X : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M F (rationalScale M α X) ≐
      rationalScale (M * F) α (embedVector M F X) := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hF] using [subst_embedVector, subst_rationalScale]
  ipra_scope c sh Δ shifting [M, F, α, X]
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hF, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hL := (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' (rationalScale M' α' X') (quo c F') hF hq_lt).eqTrans
        ((recode_eq_of_rationalEq (rationalEq_of_eq (rational_scale_at M' α' X' (quo c F') hq_lt))).eqTrans
          (normalize_fixed_point _ (multiply_guard _ _))))
    have hRX := (entry_congr (.eqRefl _) hc_eq).eqTrans
      (embedVector_at_mul M' F' X' (quo c F') hF hq_lt)
    have hR := (rational_scale_at (M' * F') α' _ c hc).eqTrans
      ((multiply_congr (.eqRefl α') hRX).eqTrans (multiply_recode_right _ _))
    exact hL.eqTrans hR.eqSymm
  · have hL := embedVector_at_nonmul M' F' (rationalScale M' α' X') c hc hnd
    have hR := (rational_scale_at (M' * F') α' _ c hc).eqTrans
      ((multiply_congr (.eqRefl α') (embedVector_at_nonmul M' F' X' c hc hnd)).eqTrans
        (RationalDivision.multiply_zero_right α'))
    exact hL.eqTrans hR.eqSymm

private theorem embedVector_product_at_mul (M F X Y a : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) (ha : Γ ⊢[PRAAx] lt a M) :
    Γ ⊢[PRAAx] entry (embedVector M F (times M X Y)) (a * F) ≐
      entry (times (M * F) (embedVector M F X) (embedVector M F Y)) (a * F) := by
  have hL : Γ ⊢[PRAAx] entry (embedVector M F (times M X Y)) (a * F) ≐
      cyclicConvRational M a X Y :=
    (embedVector_at_mul M F (times M X Y) a hF ha).eqTrans
      ((recode_eq_of_rationalEq (rationalEq_of_eq (cyclic_product_at_conv M X Y a ha))).eqTrans
        (normalize_fixed_point _ (sum_well_formed _ _ _)))
  have hR0 : Γ ⊢[PRAAx] entry (times (M * F) (embedVector M F X) (embedVector M F Y)) (a * F) ≐
      cyclicConvRational (M * F) (a * F) (embedVector M F X) (embedVector M F Y) :=
    cyclic_product_at_conv (M * F) (embedVector M F X) (embedVector M F Y) (a * F)
      (lt_mul_right ha hF)
  have hfilt : Γ ⊢[PRAAx]
      cyclicConvRational (M * F) (a * F) (embedVector M F X) (embedVector M F Y) ≐
      sum (scaledRatBody cyclicConvRationalBody) M
        (pairT F (pairT (M * F) (pairT (a * F) (pairT (embedVector M F X) (embedVector M F Y))))) := by
    unfold cyclicConvRational
    refine rational_sum_filter_mul cyclicConvRationalBody M F _ hF ?_
    ipra_enter [hj, hndj] with [hF] using [subst_rem, subst_inst2, subst_pairT, subst_embedVector, subst_scalarZero]
    ipra_scope j sh Δ shifting [M, F, a, X, Y]
    exact (cyclicConvRationalBody_at (M' * F') (a' * F')
        (embedVector M' F' X') (embedVector M' F' Y') j).eqTrans
      ((multiply_congr (embedVector_at_nonmul M' F' X' j hj hndj) (.eqRefl _)).eqTrans
        (multiply_zero_left _))
  have hcong : Γ ⊢[PRAAx]
      sum (scaledRatBody cyclicConvRationalBody) M
        (pairT F (pairT (M * F) (pairT (a * F) (pairT (embedVector M F X) (embedVector M F Y))))) ≐
      cyclicConvRational M a X Y := by
    unfold cyclicConvRational
    refine rational_sum_congr_bounded (scaledRatBody cyclicConvRationalBody)
      cyclicConvRationalBody M _ (pairT M (pairT a (pairT X Y))) ?_
    ipra_enter [hi] with [hM, hF] using [subst_inst2, subst_pairT, subst_embedVector]
    ipra_scope i sh Δ shifting [M, F, a, X, Y]
    have hsub_lt : Δ ⊢[PRAAx] lt (modSub M' a' i) M' :=
      modSub_lt (pos_of_one_le hM) a' i
    have hEX : Δ ⊢[PRAAx] entry (embedVector M' F' X') (i * F') ≐ recode (entry X' i) :=
      embedVector_at_mul M' F' X' i hF hi
    have hEY : Δ ⊢[PRAAx] entry (embedVector M' F' Y') (modSub (M' * F') (a' * F') (i * F')) ≐
        recode (entry Y' (modSub M' a' i)) :=
      (entry_congr (.eqRefl _) (modSub_mul_scale a' i hM hF)).eqTrans
        (embedVector_at_mul M' F' Y' (modSub M' a' i) hF hsub_lt)
    exact (scaledRatBody_at cyclicConvRationalBody i F' _).eqTrans
      ((cyclicConvRationalBody_at (M' * F') (a' * F')
          (embedVector M' F' X') (embedVector M' F' Y') (i * F')).eqTrans
        ((multiply_congr hEX hEY).eqTrans
          ((RationalDivision.multiply_recode_left _ _).eqTrans
            ((multiply_recode_right _ _).eqTrans
              (cyclicConvRationalBody_at M' a' X' Y' i).eqSymm))))
  exact hL.eqTrans (hR0.eqTrans (hfilt.eqTrans hcong)).eqSymm

private theorem embedVector_product_at_nonmul (M F X Y c : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] lt c (M * F)) (hnd : Γ ⊢[PRAAx] neg (rem c F ≐ zero)) :
    Γ ⊢[PRAAx] entry (embedVector M F (times M X Y)) c ≐
      entry (times (M * F) (embedVector M F X) (embedVector M F Y)) c := by
  have hL := embedVector_at_nonmul M F (times M X Y) c hc hnd
  have hR : Γ ⊢[PRAAx] entry (times (M * F) (embedVector M F X) (embedVector M F Y)) c ≐
      scalarZero := by
    refine (cyclic_product_at_conv (M * F) (embedVector M F X) (embedVector M F Y) c hc).eqTrans ?_
    unfold cyclicConvRational
    refine rational_sum_zero_of_all_zero cyclicConvRationalBody (M * F) _ ?_
    ipra_enter [hj] with [hM, hF, hc, hnd]
      using [subst_inst2, subst_pairT, subst_embedVector, subst_scalarZero, subst_rem]
    ipra_scope j sh Δ shifting [M, F, c, X, Y]
    refine (cyclicConvRationalBody_at (M' * F') c'
        (embedVector M' F' X') (embedVector M' F' Y') j).eqTrans ?_
    ipra_cases (eq_or_ne (rem j F') zero) as [hdj, hndj] with [hM, hF, hc, hnd, hj]
    · have hnd_sub := not_dvd_modSub_of_dvd_right hM hF hc hdj hnd
      have hsub_lt := modSub_lt (pos_of_one_le (positive_product hM hF)) c' j
      exact (multiply_congr (.eqRefl _)
        (embedVector_at_nonmul M' F' Y' _ hsub_lt hnd_sub)).eqTrans
        (RationalDivision.multiply_zero_right _)
    · exact (multiply_congr (embedVector_at_nonmul M' F' X' j hj hndj) (.eqRefl _)).eqTrans
        (multiply_zero_left _)
  exact hL.eqTrans hR.eqSymm

/-- 11. `embedVector M F` preserves cyclic convolution product. -/
theorem embedVector_product (M F X Y : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M F (times M X Y) ≐
      times (M * F) (embedVector M F X) (embedVector M F Y) := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hF] using [subst_embedVector, subst_times]
  ipra_scope c sh Δ shifting [M, F, X, Y]
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hM, hF, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    exact (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_product_at_mul M' F' X' Y' (quo c F') hM hF hq_lt).eqTrans
        (entry_congr (.eqRefl _) hc_eq.eqSymm))
  · exact embedVector_product_at_nonmul M' F' X' Y' c hM hF hc hnd

/-- 12. `embedVector M F` commutes with cyclic conjugation `cyclicConjugate`. -/
theorem embedVector_conjugate (M F X : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] embedVector M F (cyclicConjugate M X) ≐
      cyclicConjugate (M * F) (embedVector M F X) := by
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hF] using [subst_embedVector, subst_cyclicConjugate]
  ipra_scope c sh Δ shifting [M, F, X]
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hM, hF, hc]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hsub_lt := modSub_lt (pos_of_one_le hM) zero (quo c F')
    have hL := (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' (cyclicConjugate M' X') (quo c F') hF hq_lt).eqTrans
        ((recode_eq_of_rationalEq (rationalEq_of_eq (cyclic_conjugate_at M' X' (quo c F') hq_lt))).eqTrans
          (normalize_fixed_point _ (recode_guard _))))
    have hsub_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx]
        modSub (M' * F') zero c ≐ modSub M' zero (quo c F') * F' := by
      have h0 : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] (zero : PTm _) ≐ zero * F' := (zero_mul F').eqSymm
      have h1 : (rem c F' ≐ zero) :: Δ ⊢[PRAAx]
          modSub (M' * F') zero c ≐ modSub (M' * F') (zero * F') (quo c F' * F') := by
        ipra_congr_app modSub [.eqRefl (M' * F'), h0, hc_eq] using [subst_modSub]
      exact h1.eqTrans (modSub_mul_scale zero (quo c F') hM hF)
    have hR := (cyclic_conjugate_at (M' * F') (embedVector M' F' X') c hc).eqTrans
      (recode_eq_of_rationalEq (rationalEq_of_eq
        ((entry_congr (.eqRefl _) hsub_eq).eqTrans
          (embedVector_at_mul M' F' X' (modSub M' zero (quo c F')) hF hsub_lt))))
    exact hL.eqTrans ((normalize_fixed_point _ (recode_guard _)).eqSymm.eqTrans hR.eqSymm)
  · have hnd_sub : (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx]
        neg (rem (modSub (M' * F') zero c) F' ≐ zero) := by
      refine .impI ?_
      have hMFp : (rem (modSub (M' * F') zero c) F' ≐ zero) :: (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx]
          M' * F' ≐ succ (pred (M' * F')) :=
        pos_of_one_le (positive_product hM.wk hF.wk)
      have hFp : (rem (modSub (M' * F') zero c) F' ≐ zero) :: (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx]
          F' ≐ succ (pred F') :=
        pos_of_one_le hF.wk
      have hrem_sum := (rem_add_modSub hMFp zero c).eqTrans (rem_zero (M' * F'))
      have hdiv_eq := (div_mod_at (x := c + modSub (M' * F') zero c) hMFp).andE₁.eqTrans
        ((congrAdd (.eqRefl _) hrem_sum).eqTrans (add_zero _))
      have hdMF := DiophantineNumberTheory.Coprime.dvd_of_eq' hFp
        (x := M' * F' * quo (c + modSub (M' * F') zero c) (M' * F'))
        (w := M' * quo (c + modSub (M' * F') zero c) (M' * F'))
        ((congrMul (mul_comm M' F') (.eqRefl _)).eqTrans (mul_assoc F' M' _))
      have hsum_dvd := (congrAp2 remF hdiv_eq (.eqRefl F')).eqTrans hdMF
      have hcdvd := DiophantineNumberTheory.Coprime.dvd_sub' hFp hsum_dvd Prf.hyp0
      exact hnd.wk.impE hcdvd
    have hsub_lt := modSub_lt (pos_of_one_le (positive_product hM hF)) zero c
    have hrc := normalize_fixed_point (Γ := (neg (rem c F' ≐ zero)) :: Δ) scalarZero
      (RationalNormalForm.normalize_well_formed (ZT.ofNat zero) one (le_refl one))
    have hR := (cyclic_conjugate_at (M' * F') (embedVector M' F' X') c hc).eqTrans
      ((recode_eq_of_rationalEq (rationalEq_of_eq
          (embedVector_at_nonmul M' F' X' _ hsub_lt hnd_sub))).eqTrans hrc)
    exact (embedVector_at_nonmul M' F' (cyclicConjugate M' X') c hc hnd).eqTrans hR.eqSymm

/-- 13. `embedVector M F` commutes with unit dilation `dilate` for `gcd(u, M * F) = 1`. -/
theorem embedVector_dilate (M F u X : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] gcd u (M * F) ≐ one) :
    Γ ⊢[PRAAx] embedVector M F (dilate M u X) ≐ dilate (M * F) u (embedVector M F X) := by
  have hFp := pos_of_one_le hF
  have huF : Γ ⊢[PRAAx] gcd u F ≐ one :=
    Gcd.coprime_divisors hu (LeanProofs.IPRA.dvd_refl u)
      (DiophantineNumberTheory.Coprime.dvd_of_eq' hFp (w := M) (mul_comm M F))
  refine packed_vectors_eq_of_entries (M * F) _ _ ⟨embedBody, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hc] with [hM, hF, huF] using [subst_embedVector, subst_dilate, ↓Gcd.subst_gcd]
  ipra_scope c sh Δ shifting [M, F, u, X]
  have hMFp := pos_of_one_le (positive_product hM hF)
  have hrem_lt : Δ ⊢[PRAAx] lt (rem (u' * c) (M' * F')) (M' * F') :=
    (div_mod_at (x := u' * c) hMFp).andE₂
  ipra_cases (eq_or_ne (rem c F') zero) as [hd, hnd] with [hM, hF, huF, hc, hrem_lt]
  · have hc_eq : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F' * F' :=
      (dvd_of_rem_eq_zero hF hd).eqTrans (mul_comm _ _)
    have hq_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F') M' :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hrem_q_lt : (rem c F' ≐ zero) :: Δ ⊢[PRAAx] lt (rem (u' * quo c F') M') M' :=
      (div_mod_at (x := u' * quo c F') (pos_of_one_le hM)).andE₂
    have hL := (entry_congr (.eqRefl _) hc_eq).eqTrans
      ((embedVector_at_mul M' F' (dilate M' u' X') (quo c F') hF hq_lt).eqTrans
        (recode_eq_of_rationalEq (rationalEq_of_eq (dilate_at u' X' hq_lt))))
    have huc_rem : (rem c F' ≐ zero) :: Δ ⊢[PRAAx]
        rem (u' * c) (M' * F') ≐ rem (u' * quo c F') M' * F' :=
      (congrAp2 remF ((congrMul (.eqRefl u') hc_eq).eqTrans (mul_assoc u' (quo c F') F').eqSymm)
        (.eqRefl (M' * F'))).eqTrans
        (rem_mul_scale (u' * quo c F') hM hF)
    have hR := (dilate_at u' (embedVector M' F' X') hc).eqTrans
      ((entry_congr (.eqRefl _) huc_rem).eqTrans
        (embedVector_at_mul M' F' X' (rem (u' * quo c F') M') hF hrem_q_lt))
    exact hL.eqTrans hR.eqSymm
  · have hnd_rem : (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx]
        neg (rem (rem (u' * c) (M' * F')) F' ≐ zero) := by
      refine .impI ?_
      have hFp : (rem (rem (u' * c) (M' * F')) F' ≐ zero) :: (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx]
          F' ≐ succ (pred F') := pos_of_one_le hF.wk
      have hMFp' : (rem (rem (u' * c) (M' * F')) F' ≐ zero) :: (neg (rem c F' ≐ zero)) :: Δ ⊢[PRAAx]
          M' * F' ≐ succ (pred (M' * F')) := pos_of_one_le (positive_product hM.wk hF.wk)
      have hdd := Division.rem_rem_of_mul (x := u' * c) hFp hMFp' (mul_comm M' F')
      have hd_uc := hdd.eqSymm.eqTrans Prf.hyp0
      have hd_c := DiophantineNumberTheory.Coprime.gauss hFp
        (DiophantineNumberTheory.Coprime.gcd_comm_one hFp huF.wk) hd_uc
      exact hnd.wk.impE hd_c
    exact (embedVector_at_nonmul M' F' (dilate M' u' X') c hc hnd).eqTrans
      ((dilate_at u' (embedVector M' F' X') hc).eqTrans
        (embedVector_at_nonmul M' F' X' _ hrem_lt hnd_rem)).eqSymm

/-- 14. Composition of period-refinement embeddings: `embedVector (M * F₁) F₂ ∘ embedVector M F₁ = embedVector M (F₁ * F₂)`. -/
theorem embedVector_comp (M F₁ F₂ X : PTm n)
    (hF₁ : Γ ⊢[PRAAx] le one F₁) (hF₂ : Γ ⊢[PRAAx] le one F₂) :
    Γ ⊢[PRAAx] embedVector (M * F₁) F₂ (embedVector M F₁ X) ≐ embedVector M (F₁ * F₂) X := by
  have hassoc : Γ ⊢[PRAAx] (M * F₁) * F₂ ≐ M * (F₁ * F₂) := mul_assoc M F₁ F₂
  have hF₁₂ : Γ ⊢[PRAAx] le one (F₁ * F₂) := positive_product hF₁ hF₂
  have hR_len : Γ ⊢[PRAAx] embedVector M (F₁ * F₂) X ≐
      sequence embedBody ((M * F₁) * F₂) (pairT (F₁ * F₂) X) := by
    unfold embedVector
    ipra_congr_app (sequence embedBody) [hassoc.eqSymm, .eqRefl (pairT (F₁ * F₂) X)] using [subst_sequence]
  refine (Prf.eqTrans ?_ hR_len.eqSymm)
  refine packed_vectors_eq_of_entries ((M * F₁) * F₂) _ _ ⟨embedBody, _, rfl⟩ ⟨embedBody, _, rfl⟩ ?_
  ipra_enter [hc] with [hF₁, hF₂, hF₁₂, hassoc] using [subst_embedVector, subst_sequence, subst_pairT]
  ipra_scope c sh Δ shifting [M, F₁, F₂, X]
  have hc' : Δ ⊢[PRAAx] lt c (M' * (F₁' * F₂')) := lt_congr (.eqRefl c) hassoc hc
  have hR_seq : Δ ⊢[PRAAx] entry (sequence embedBody ((M' * F₁') * F₂') (pairT (F₁' * F₂') X')) c ≐
      entry (embedVector M' (F₁' * F₂') X') c := by
    refine entry_congr ?_ (.eqRefl c)
    unfold embedVector
    have ha' : Δ ⊢[PRAAx] (M' * F₁') * F₂' ≐ M' * (F₁' * F₂') := mul_assoc M' F₁' F₂'
    ipra_congr_app (sequence embedBody) [ha', .eqRefl (pairT (F₁' * F₂') X')] using [subst_sequence]
  refine Prf.eqTrans ?_ hR_seq.eqSymm
  ipra_cases (eq_or_ne (rem c F₂') zero) as [hd₂, hnd₂] with [hF₁, hF₂, hF₁₂, hassoc, hc, hc']
  · have hc_eq : (rem c F₂' ≐ zero) :: Δ ⊢[PRAAx] c ≐ quo c F₂' * F₂' :=
      (dvd_of_rem_eq_zero hF₂ hd₂).eqTrans (mul_comm _ _)
    have hq₂_lt : (rem c F₂' ≐ zero) :: Δ ⊢[PRAAx] lt (quo c F₂') (M' * F₁') :=
      lt_of_mul_lt_mul_right (lt_congr hc_eq (.eqRefl _) hc)
    have hL0 := (entry_congr (.eqRefl _) hc_eq).eqTrans
      (embedVector_at_mul (M' * F₁') F₂' (embedVector M' F₁' X') (quo c F₂') hF₂ hq₂_lt)
    ipra_cases (eq_or_ne (rem (quo c F₂') F₁') zero) as [hd₁, hnd₁]
      with [hF₁, hF₂, hF₁₂, hc', hq₂_lt, hc_eq, hL0]
    · have hq₂_eq : _ ⊢[PRAAx] quo c F₂' ≐ quo (quo c F₂') F₁' * F₁' :=
        (dvd_of_rem_eq_zero hF₁ hd₁).eqTrans (mul_comm _ _)
      have hq₁_lt : _ ⊢[PRAAx] lt (quo (quo c F₂') F₁') M' :=
        lt_of_mul_lt_mul_right (lt_congr hq₂_eq (.eqRefl _) hq₂_lt)
      have hc_eq₂ : _ ⊢[PRAAx] c ≐ quo (quo c F₂') F₁' * (F₁' * F₂') :=
        hc_eq.eqTrans ((congrMul hq₂_eq (.eqRefl F₂')).eqTrans (mul_assoc _ _ _))
      have hL := hL0.eqTrans
        ((recode_eq_of_rationalEq (rationalEq_of_eq
            ((entry_congr (.eqRefl _) hq₂_eq).eqTrans
              (embedVector_at_mul M' F₁' X' _ hF₁ hq₁_lt)))).eqTrans
          (normalize_fixed_point _ (recode_guard _)))
      have hR := (entry_congr (.eqRefl _) hc_eq₂).eqTrans
        (embedVector_at_mul M' (F₁' * F₂') X' _ hF₁₂ hq₁_lt)
      exact hL.eqTrans hR.eqSymm
    · have hnd₁₂ : (neg (rem (quo c F₂') F₁' ≐ zero)) :: (rem c F₂' ≐ zero) :: Δ ⊢[PRAAx]
          neg (rem c (F₁' * F₂') ≐ zero) := by
        refine .impI ?_
        have hF₂p : (rem c (F₁' * F₂') ≐ zero) :: (neg (rem (quo c F₂') F₁' ≐ zero)) :: (rem c F₂' ≐ zero) :: Δ ⊢[PRAAx]
            F₂' ≐ succ (pred F₂') := pos_of_one_le hF₂.wk
        have heq_mul := dvd_of_rem_eq_zero (a := c) hF₁₂.wk Prf.hyp0
        have heq_cancel : _ ⊢[PRAAx] F₂' * quo c F₂' ≐ F₂' * (F₁' * quo c (F₁' * F₂')) :=
          (mul_comm F₂' (quo c F₂')).eqTrans (hc_eq.wk.eqSymm.eqTrans
            (heq_mul.eqTrans ((congrMul (mul_comm F₁' F₂') (.eqRefl _)).eqTrans (mul_assoc F₂' F₁' _))))
        have hq₂_dvd := Combinatorics.BinomialIdentities.mul_cancel hF₂p heq_cancel
        have hrem0 := (congrAp2 remF (hq₂_dvd.eqTrans (mul_comm _ _)) (.eqRefl F₁')).eqTrans
          (quo_rem_mul_right _ hF₁.wk).andE₂
        exact hnd₁.wk.impE hrem0
      have hrc := normalize_fixed_point
        (Γ := (neg (rem (quo c F₂') F₁' ≐ zero)) :: (rem c F₂' ≐ zero) :: Δ) scalarZero
        (RationalNormalForm.normalize_well_formed (ZT.ofNat zero) one (le_refl one))
      have hL := hL0.eqTrans
        ((recode_eq_of_rationalEq (rationalEq_of_eq
            (embedVector_at_nonmul M' F₁' X' (quo c F₂') hq₂_lt hnd₁))).eqTrans hrc)
      have hR := embedVector_at_nonmul M' (F₁' * F₂') X' c hc' hnd₁₂
      exact hL.eqTrans hR.eqSymm
  · have hnd₁₂ : (neg (rem c F₂' ≐ zero)) :: Δ ⊢[PRAAx] neg (rem c (F₁' * F₂') ≐ zero) := by
      refine .impI ?_
      have hF₂p : (rem c (F₁' * F₂') ≐ zero) :: (neg (rem c F₂' ≐ zero)) :: Δ ⊢[PRAAx]
          F₂' ≐ succ (pred F₂') := pos_of_one_le hF₂.wk
      have hd := DiophantineNumberTheory.Coprime.dvd_trans' hF₂p
        (pos_of_one_le hF₁₂.wk)
        (DiophantineNumberTheory.Coprime.dvd_of_eq' hF₂p (w := F₁') (mul_comm F₁' F₂'))
        Prf.hyp0
      exact hnd₂.wk.impE hd
    exact (embedVector_at_nonmul (M' * F₁') F₂' _ c hc hnd₂).eqTrans
      (embedVector_at_nonmul M' (F₁' * F₂') X' c hc' hnd₁₂).eqSymm

/-! ## Cyclic-ring homomorphism `embedHom : Carrier Γ M →+* Carrier Γ (M * F)` -/

namespace CyclicRing

/-- 15. Canonical period-refinement ring homomorphism `Carrier Γ M →+* Carrier Γ (M * F)`. -/
def embedHom {M F : PTm n} (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F) :
    Carrier Γ M →+* Carrier Γ (M * F) where
  toFun := Quotient.map (embedVector M F) fun _ _ h => by
    change Γ ⊢[PRAAx] reduce (M * F) (embedVector M F _) ≐ reduce (M * F) (embedVector M F _)
    exact (embedVector_reduce M F _).eqTrans
      ((embedVector_congr_reduce M F hF h).eqTrans (embedVector_reduce M F _).eqSymm)
  map_zero' := of_congr Γ (M * F) (embedVector_zero M F)
  map_one' := of_congr Γ (M * F) (embedVector_basis_zero M F hM hF)
  map_add' a b := by
    induction a using vector_ind Γ M
    induction b using vector_ind Γ M
    exact of_congr Γ (M * F) (embedVector_add M F _ _ hF)
  map_mul' a b := by
    induction a using vector_ind Γ M
    induction b using vector_ind Γ M
    exact of_congr Γ (M * F) (embedVector_product M F _ _ hM hF)

/-- 16. Evaluation of `embedHom` on a represented packed vector. -/
theorem of_embedVector {M F : PTm n} (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F)
    (X : PTm n) :
    ofVector Γ (M * F) (embedVector M F X) = embedHom hM hF (ofVector Γ M X) := rfl

/-- 17. `embedHom` is `ℚ`-linear (`scale`). -/
theorem embedHom_scale {M F : PTm n} (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le one F)
    (α : PTm n) (a : Carrier Γ M) :
    embedHom hM hF (scale Γ M α a) = scale Γ (M * F) α (embedHom hM hF a) := by
  induction a using vector_ind Γ M
  exact of_congr Γ (M * F) (embedVector_scale M F α _ hF)

/-- 18. `embedHom` commutes with cyclic conjugation (`adjoint`). -/
theorem embedHom_adjoint {M F : PTm n}
    (hM2 : Γ ⊢[PRAAx] le two M) (hF : Γ ⊢[PRAAx] le one F)
    (hMF2 : Γ ⊢[PRAAx] le two (M * F)) (a : Carrier Γ M) :
    embedHom (le_trans Common.one_le_two hM2) hF (adjoint hM2 a) =
      adjoint hMF2 (embedHom (le_trans Common.one_le_two hM2) hF a) := by
  induction a using vector_ind Γ M
  rename_i X
  have hM := le_trans Common.one_le_two hM2
  rw [← of_conjugate X hM2, ← of_embedVector hM hF,
      ← of_embedVector hM hF, ← of_conjugate _ hMF2]
  exact of_congr Γ (M * F) (embedVector_conjugate M F X hM hF)

/-- 19. `embedHom` commutes with unit dilation (`dilation`). -/
theorem embedHom_dilation {M F u : PTm n}
    (hM2 : Γ ⊢[PRAAx] le two M) (hF : Γ ⊢[PRAAx] le one F)
    (hMF2 : Γ ⊢[PRAAx] le two (M * F))
    (hu : Γ ⊢[PRAAx] gcd u (M * F) ≐ one) (huM : Γ ⊢[PRAAx] gcd u M ≐ one)
    (a : Carrier Γ M) :
    embedHom (le_trans Common.one_le_two hM2) hF (dilation hM2 huM a) =
      dilation hMF2 hu (embedHom (le_trans Common.one_le_two hM2) hF a) := by
  induction a using vector_ind Γ M
  rename_i X
  have hM := le_trans Common.one_le_two hM2
  rw [← of_dilate X hM2 huM, ← of_embedVector hM hF,
      ← of_embedVector hM hF, ← of_dilate _ hMF2 hu]
  exact of_congr Γ (M * F) (embedVector_dilate M F u X hM hF hu)

end CyclicRing

#print axioms embedVector_at
#print axioms embedVector_at_mul
#print axioms embedVector_at_nonmul
#print axioms embedVector_reduce
#print axioms embedVector_congr_reduce
#print axioms embedVector_zero
#print axioms embedVector_basis
#print axioms embedVector_basis_zero
#print axioms embedVector_add
#print axioms embedVector_scale
#print axioms embedVector_product
#print axioms embedVector_conjugate
#print axioms embedVector_dilate
#print axioms embedVector_comp
#print axioms CyclicRing.embedHom
#print axioms CyclicRing.of_embedVector
#print axioms CyclicRing.embedHom_scale
#print axioms CyclicRing.embedHom_adjoint
#print axioms CyclicRing.embedHom_dilation

end LeanProofs.IPRA.Algebra.FiniteAlgebra
