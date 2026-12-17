import IPRADerivations.Algebra.FiniteSeries.PolyRamifiedTower

/-!
# Constructive Ramified Tower Isomorphism, Kernel Lift & Root-Evaluation Transport

Continuation of `PolyRamifiedTower` proving the sharp general two-sided algebra
isomorphism $\mathcal{A} \cong E[X]/(X^D - z \cdot U_0)$, ring laws, residue projection,
ramified kernel lift, `jetMap` naturality, and scalar root-evaluation transport for
$\mathcal{A} = (R[T]/(T^N)) / (f_0(T)^D - z \cdot U_0(T))$ with zero `GRH` dependencies.

## Main Definitions & Theorems
- **Section 3 (Injectivity, Two-Sided Isomorphism & Ring Laws)**:
  `poly_towerEncode_mul_pow_trunc`, `poly_towerEncode_zero_of_annihilated`,
  `poly_towerEncode_injective_zero`, `poly_towerEncode_injective`,
  `poly_towerDecode_encode`, `poly_towerDecode_add`, `poly_towerDecode_act`,
  `poly_towerDecode_embed`, `poly_towerDecode_param_pow`, `polyTowerShiftVec`,
  `poly_towerEncode_mul_X`.
- **Section 4 (Residue Projection, Ramified Kernel Lift, `jetMap` & Root Evaluation)**:
  `poly_ramified_residue_proj`, `polyRamifiedKernelLow`, `polyRamifiedKernelHigh`,
  `polyRamifiedKernelQuot`, `poly_ramified_kernel_lift`, `poly_ramified_kernel_zero`,
  `jet_map_polyRamifiedMod`, `jet_map_polyTowerEmbed`, `jet_map_polyTowerEncode`,
  `poly_eval_ramified_param_pow_top`, `polyTowerEvalSum`,
  `poly_eval_towerEncode_of_root`, `poly_eval_ramified_decomp_of_root`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Small Private Helpers -/

omit [Coefficients] in
private theorem prti_subst_up_shift {m k : ℕ} (σ : Fin m → PTm k) (t : PTm m) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => Syn.var i.succ) t) = Syn.shift (Syn.subst σ t) := by
  change Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

omit [Coefficients] in
private theorem prti_add_monus (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] a + monus b a ≐ b :=
  (eq_add_of_le h).eqSymm

omit [Coefficients] in
private theorem prti_mul_le_mul_left (a b c : PTm n) (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a * b) (a * c) :=
  le_congr (.eqRefl (a * b))
    ((by ipra_ring : Γ ⊢[PRAAx] a * b + a * monus c b ≐ a * (b + monus c b)).eqTrans
      (congrMul (.eqRefl a) (prti_add_monus b c h)))
    (le_add_right (a * b) (a * monus c b))

omit [Coefficients] in
private theorem prti_mul_le_self_left (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a * b) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] a * one ≐ a) (.eqRefl (a * b))
    (prti_mul_le_mul_left a one b hb)

omit [Coefficients] in
private theorem prti_lt_pred_of_lt (m D : PTm n) (hm : Γ ⊢[PRAAx] lt m D) :
    Γ ⊢[PRAAx] m + monus D (succ m) ≐ pred D := by
  have hsum : Γ ⊢[PRAAx] succ (m + monus D (succ m)) ≐ D :=
    (succ_add m (monus D (succ m))).eqSymm.eqTrans (prti_add_monus (succ m) D hm)
  exact (pred_succ (m + monus D (succ m))).eqSymm.eqTrans (congrPred hsum)

omit [Coefficients] in
private theorem prti_add_monus_split (k j D : PTm n)
    (hkj : Γ ⊢[PRAAx] le k j) (hkD : Γ ⊢[PRAAx] le k D) :
    Γ ⊢[PRAAx] j + monus D k ≐ D + monus j k := by
  have hj := prti_add_monus k j hkj
  have hD := prti_add_monus k D hkD
  have h1 : Γ ⊢[PRAAx] j + monus D k ≐ (k + monus j k) + monus D k :=
    congrAdd hj.eqSymm (.eqRefl _)
  have h2 : Γ ⊢[PRAAx] (k + monus j k) + monus D k ≐ (k + monus D k) + monus j k := by
    ipra_ring
  exact h1.eqTrans (h2.eqTrans (congrAdd hD (.eqRefl _)))

omit [Coefficients] in
private theorem prti_le_two_mul_of_add_one (d c N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + c) N) :
    Γ ⊢[PRAAx] le (two * d) N :=
  le_trans (le_add_right (two * d) c) h

omit [Coefficients] in
private theorem prti_lt_of_two_mul_add_one (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + one) N) :
    Γ ⊢[PRAAx] lt d N :=
  le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] d + one ≐ succ d)
    (by ipra_ring : Γ ⊢[PRAAx] (d + one) + d ≐ two * d + one)
    (le_add_right (d + one) d)) h

omit [Coefficients] in
private theorem prti_le_two_mul_one_of_succ (d a N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + succ a) N) :
    Γ ⊢[PRAAx] le (two * d + one) N :=
  le_trans (le_congr (.eqRefl (two * d + one))
    (by ipra_ring : Γ ⊢[PRAAx] (two * d + one) + a ≐ two * d + succ a)
    (le_add_right (two * d + one) a)) h

omit [Coefficients] in
private theorem prti_le_two_mul_add_of_succ (d a N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d + succ a) N) :
    Γ ⊢[PRAAx] le (two * d + a) N :=
  le_trans (le_congr (.eqRefl (two * d + a)) (add_succ (two * d) a).eqSymm
    (le_succ_self (two * d + a))) h

omit [Coefficients] in
private theorem prti_le_dd_of_two_mul (d N : PTm n)
    (h : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] le ((d + zero) + (d + zero)) N :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] two * d ≐ (d + zero) + (d + zero)) (.eqRefl N) h

private theorem prti_unit_red [ModularCoefficients] [UnitalCoefficients]
    (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  jet_unit_one q F R S N hq hF hR

private theorem prti_jet_scale_zero_scalar [ModularCoefficients]
    (q F N A : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N zero A ≐ jetZero q F N := by
  refine poly_eq_of_entries q F N _ _ (poly_scale_red q F N zero A pos) (poly_zero_red q F N) ?_
  ipra_enter [hi] with [pos] using [subst_jetScale, subst_jetZero]
  ipra_scope i sh Δ shifting [q, F, N, A]
  exact (jet_scale_at q' F' N' zero A' i hi).eqTrans
    ((coeff_scale_zero q' F' (entry A' i) pos).eqTrans (jet_zero_at q' F' N' i hi).eqSymm)

private theorem prti_eq_of_sub_zero [ModularCoefficients]
    (q F N A B : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (hB : Γ ⊢[PRAAx] jetScale q F N one B ≐ B)
    (hsub : Γ ⊢[PRAAx] polySub q F N A B ≐ jetZero q F N) :
    Γ ⊢[PRAAx] A ≐ B :=
  poly_eq_of_sub_zero q F N A B pos hA hB hsub

private theorem prti_modMul_act_right [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (jetAct q F R S N z B) ≐
      jetAct q F R S N z (polyModMul q F R S N G d A B) :=
  (poly_modMul_comm q F R S N G d A (jetAct q F R S N z B) hq hF).eqTrans
    ((poly_modMul_act_left q F R S N G d z B A hq hF hR hG).eqTrans
      (jet_act_congr q F R S N (.eqRefl z) (poly_modMul_comm q F R S N G d B A hq hF)))

private theorem prti_modMul_assoc_swap12 [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) (h2d : Γ ⊢[PRAAx] le (two * d) N) :
    Γ ⊢[PRAAx] polyModMul q F R S N G d A (polyModMul q F R S N G d B C) ≐
      polyModMul q F R S N G d B (polyModMul q F R S N G d A C) :=
  (poly_modMul_assoc q F R S N G d A B C hq hF hR hG h2d).eqSymm.eqTrans
    ((poly_modMul_congr q F R S N G d (poly_modMul_comm q F R S N G d A B hq hF) (.eqRefl C)).eqTrans
      (poly_modMul_assoc q F R S N G d B A C hq hF hR hG h2d))

omit [Coefficients] in
private theorem prti_eq_of_eqb_ne_zero {a b : PTm n} (h : Γ ⊢[PRAAx] neg (eqb a b ≐ zero)) :
    Γ ⊢[PRAAx] a ≐ b :=
  .orE (eq_or_ne a b) Prf.hyp0 (.botE _ (h.wk.impE (eqb_of_ne Prf.hyp0)))

omit [Coefficients] in
private def prtiZeroTest : PTm 2 :=
  eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1))

omit [Coefficients] in
private theorem prti_zeroTest_eval (c Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 prtiZeroTest i (pairT c Z) ≐ eqb (entry c i) Z := by
  ipra_eval [prtiZeroTest, subst_eqb, subst_entry]

private theorem prti_zeroMu_prefix (q F N c D : PTm n) :
    Γ ⊢[PRAAx] polyTowerVecZeroFm q F N (Search.mu prtiZeroTest D (pairT c (jetZero q F N))) c := by
  ipra_enter [hj] using [subst_polyTowerVecZeroFm, subst_ap2, subst_pairT, subst_jetZero, subst_entry]
  ipra_scope j sh Δ shifting [q, F, N, c, D]
  exact prti_eq_of_eqb_ne_zero (.impI ((Search.search_minimal hj).wk.impE
    ((prti_zeroTest_eval c' (jetZero q' F' N') j).wk.eqTrans Prf.hyp0)))

private theorem prti_zeroMu_eq_implies_zero (q F N c D : PTm n)
    (h : Γ ⊢[PRAAx] Search.mu prtiZeroTest D (pairT c (jetZero q F N)) ≐ D) :
    Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D c := by
  have hp := prti_zeroMu_prefix (Γ := Γ) q F N c D
  ipra_enter [hj] with [h, hp] using [subst_polyTowerVecZeroFm, subst_ap2, subst_pairT, subst_jetZero, subst_entry]
  ipra_scope j sh Δ shifting [q, F, N, c, D]
  exact poly_towerVecZero_of_fm q' F' N' (Search.mu prtiZeroTest D' (pairT c' (jetZero q' F' N'))) c' j
    hp (lt_congr (.eqRefl j) h.eqSymm hj)

private def prtiAnnihTestData (q F R S N zp c : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT N (pairT zp c))
omit [Coefficients] in
ipra_subst prtiAnnihTestData

private def prtiAnnihTest : PTm 2 :=
  let L := fstT (var 1)
  let R1 := sndT (var 1)
  let qF := fstT L
  let rs := sndT L
  let N := fstT R1
  let zpc := sndT R1
  eqb (jetAct (fstT qF) (sndT qF) (fstT rs) (sndT rs) N (fstT zpc) (entry (sndT zpc) (var 0)))
    (jetZero (fstT qF) (sndT qF) N)

private theorem prti_annihTest_eval (q F R S N zp c i : PTm n) :
    Γ ⊢[PRAAx] inst2 prtiAnnihTest i (prtiAnnihTestData q F R S N zp c) ≐
      eqb (jetAct q F R S N zp (entry c i)) (jetZero q F N) := by
  ipra_eval [prtiAnnihTest, prtiAnnihTestData, subst_eqb, subst_jetAct, subst_entry, subst_jetZero]

private def prtiAnnihMu (q F R S N zp c D : PTm n) : PTm n :=
  Search.mu prtiAnnihTest D (prtiAnnihTestData q F R S N zp c)
omit [Coefficients] in
ipra_subst prtiAnnihMu [subst_ap2, subst_prtiAnnihTestData]

private theorem prti_annihMu_at (q F R S N zp c D j : PTm n)
    (hmu : Γ ⊢[PRAAx] prtiAnnihMu q F R S N zp c D ≐ D)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] jetAct q F R S N zp (entry c j) ≐ jetZero q F N := by
  have hlt : Γ ⊢[PRAAx] lt j (Search.mu prtiAnnihTest D (prtiAnnihTestData q F R S N zp c)) :=
    lt_congr (.eqRefl j) hmu.eqSymm hj
  have hne : Γ ⊢[PRAAx] neg (eqb (jetAct q F R S N zp (entry c j)) (jetZero q F N) ≐ zero) :=
    .impI ((Search.search_minimal hlt).wk.impE
      ((prti_annihTest_eval q F R S N zp c j).wk.eqTrans Prf.hyp0))
  exact prti_eq_of_eqb_ne_zero hne

private theorem prti_annihMu_eq_of_all (q F R S N zp c D : PTm n)
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift zp)
        (entry (Syn.shift c) (var 0)) ≐
        jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] prtiAnnihMu q F R S N zp c D ≐ D := by
  let x := prtiAnnihTestData q F R S N zp c
  let μ := Search.mu prtiAnnihTest D x
  have hsp := Search.search_spec (f := prtiAnnihTest) (Γ := Γ) D zero x
  refine .orE (lt_or_eq_of_le hsp.andE₁) ?_ Prf.hyp0
  have hlt : (lt μ D :: Γ) ⊢[PRAAx] lt μ D := Prf.hyp0
  have hinst : (lt μ D :: Γ) ⊢[PRAAx] _ := Prf.allE μ hall.wk
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_jetAct, subst_entry, subst_jetZero,
    Syn.subst_inst_shift] at hinst
  have heq : (lt μ D :: Γ) ⊢[PRAAx] jetAct q F R S N zp (entry c μ) ≐ jetZero q F N :=
    hinst.impE hlt
  have h1 : (lt μ D :: Γ) ⊢[PRAAx] eqb (jetAct q F R S N zp (entry c μ)) (jetZero q F N) ≐ one :=
    eqb_of_eq heq
  have h0 : (lt μ D :: Γ) ⊢[PRAAx] eqb (jetAct q F R S N zp (entry c μ)) (jetZero q F N) ≐ zero :=
    (prti_annihTest_eval q F R S N zp c μ).eqSymm.eqTrans (hsp.wk.andE₂.andE₁.impE hlt)
  exact .botE _ (succ_ne_zero (h1.eqSymm.eqTrans h0))

/-! ## Section 3: Sharp General Injectivity, Two-Sided Isomorphism & Ring Laws -/

/-- Auxiliary cancellation sweep across `r ≤ D`: multiplying `Φ(c, r)` by `X^(D - (m + 1))`
when every digit `c_j` is killed by `z` and `c_0 = ⋯ = c_{m-1} = 0`. -/
theorem poly_towerEncode_mul_pow_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 W _C c D m r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hmD : Γ ⊢[PRAAx] lt m D) (hrD : Γ ⊢[PRAAx] le r D)
    (hkill : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift z)
        (entry (Syn.shift c) (var 0)) ≐
        jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N)))
    (hprev0 : Γ ⊢[PRAAx] polyTowerVecZeroFm q F N m c) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let X := polyModPow q F R S N G d f0 (monus D (succ m))
    Γ ⊢[PRAAx]
      (le r m ⟶ polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c r) X ≐
        jetZero q F N) ⋏
      (lt m r ⟶ polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c r) X ≐
        polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry c m))
          (polyModPow q F R S N G d f0 (pred D))) := by
  intro G d X
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prti_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prti_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prti_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hXD := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN1
  dsimp only [G, d] at hG hd h2d
  dsimp only at hXD
  have himp : Γ ⊢[PRAAx] le r D ⟶
      (le r m ⟶ polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c r) X ≐
        jetZero q F N) ⋏
      (lt m r ⟶ polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c r) X ≐
        polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry c m))
          (polyModPow q F R S N G d f0 (pred D))) := by
    dsimp only [G, d, X]
    ipra_induct r using [subst_polyTowerEncode, subst_polyModMul, subst_polyTowerEmbed,
      subst_polyModPow, subst_jetZero, subst_entry, PTm.subst_monus, PTm.subst_pred,
      subst_polyRamifiedMod, PTm.subst_mul]
    · ipra_enter [_h0] with [hq, hF, hR, hG] using
        [subst_polyTowerEncode, subst_polyModMul, subst_polyTowerEmbed,
          subst_polyModPow, subst_jetZero, subst_entry, PTm.subst_monus, PTm.subst_pred,
          subst_polyRamifiedMod, PTm.subst_mul]
      refine .andI (.impI ?_) (.impI ?_)
      · exact (poly_modMul_congr q F R S N G d
          (poly_towerEncode_zero q F R S N G d f0 a W c) (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q F R S N G d _ hq.wk hF.wk hR.wk hG.wk)
      · exact le_lt_absurd _ (zero_le m) Prf.hyp0
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, haN, hmD, hkill, hprev0, hXD] using
        [subst_polyTowerEncode, subst_polyModMul, subst_polyTowerEmbed,
          subst_polyModPow, subst_jetZero, subst_entry, PTm.subst_monus, PTm.subst_pred,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyMonic, subst_polyTowerVecZeroFm, subst_jetAct]
      ipra_enter [hr'] with [ih, pos, hq, hF, hR, hG, hd, h2d, haN, hmD, hkill, hprev0, hXD] using
        [subst_polyTowerEncode, subst_polyModMul, subst_polyTowerEmbed,
          subst_polyModPow, subst_jetZero, subst_entry, PTm.subst_monus, PTm.subst_pred,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyMonic, subst_polyTowerVecZeroFm, subst_jetAct]
      ipra_scope r' sh Δ shifting [q, F, R, S, N, f0, a, z, U0, W, c, D, m]
      let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
      let d' := a' * D'
      let X' := polyModPow q' F' R' S' N' G' d' f0' (monus D' (succ m'))
      have hprev := ih.impE (le_trans (le_succ_self r') hr')
      have hsplit : Δ ⊢[PRAAx] _ := poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' r'
      have hmul_dist : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' (polyTowerEncode q' F' R' S' N' G' d' f0' a' W' c' (succ r')) X' ≐
          jetAdd q' F' N'
            (polyModMul q' F' R' S' N' G' d' (polyTowerEncode q' F' R' S' N' G' d' f0' a' W' c' r') X')
            (polyModMul q' F' R' S' N' G' d'
              (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' r'))
              (polyModPow q' F' R' S' N' G' d' f0' (r' + monus D' (succ m')))) :=
        (poly_modMul_congr q' F' R' S' N' G' d' hsplit (.eqRefl X')).eqTrans
          ((poly_modMul_add_left q' F' R' S' N' G' d' _ _ X' hq hF hR hG).eqTrans
            (jet_add_congr q' F' N' (.eqRefl _)
              ((poly_modMul_assoc q' F' R' S' N' G' d' _ _ X' hq hF hR hG h2d).eqTrans
                (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
                  (poly_modPow_add q' F' R' S' N' G' d' f0' r' (monus D' (succ m'))
                    hq hF hR hG hd h2d).eqSymm))))
      refine .andI (.impI ?_) (.impI ?_)
      · have hr'_le_m : (le (succ r') m' :: Δ) ⊢[PRAAx] le r' m' := le_of_lt Prf.hyp0
        have hr'_lt_m : (le (succ r') m' :: Δ) ⊢[PRAAx] lt r' m' := Prf.hyp0
        have hP1 := hprev.wk.andE₁.impE hr'_le_m
        have hc0 := poly_towerVecZero_of_fm q' F' N' m' c' r' hprev0.wk hr'_lt_m
        have hP2 : (le (succ r') m' :: Δ) ⊢[PRAAx]
            polyModMul q' F' R' S' N' G' d'
              (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' r'))
              (polyModPow q' F' R' S' N' G' d' f0' (r' + monus D' (succ m'))) ≐ jetZero q' F' N' :=
          (poly_modMul_congr q' F' R' S' N' G' d'
            ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hc0).eqTrans
              (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a' hq.wk hF.wk hR.wk hG.wk haN.wk))
            (.eqRefl _)).eqTrans
            (poly_modMul_zero_left q' F' R' S' N' G' d' _ hq.wk hF.wk hR.wk hG.wk)
        exact hmul_dist.wk.eqTrans ((jet_add_congr q' F' N' hP1 hP2).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos.wk (poly_zero_red q' F' N')))
      · refine .orE (Order.lt_succ_cases Prf.hyp0) ?_ ?_
        · -- Case `m' < r'`: term at `r'` contains `X^D = z • U0` which kills `c_{r'}`!
          have hm_lt_r' : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx] lt m' r' := Prf.hyp0
          have hP1 := hprev.wk.wk.andE₂.impE hm_lt_r'
          have hsm_le_r' : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx] le (succ m') r' := hm_lt_r'
          have hsm_le_D' : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx] le (succ m') D' := hmD.wk.wk
          have hexp_eq := prti_add_monus_split (succ m') r' D' hsm_le_r' hsm_le_D'
          have hXpow : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx]
              polyModPow q' F' R' S' N' G' d' f0' (r' + monus D' (succ m')) ≐
              polyModMul q' F' R' S' N' G' d' (jetAct q' F' R' S' N' z' U0')
                (polyModPow q' F' R' S' N' G' d' f0' (monus r' (succ m'))) :=
            (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl f0') hexp_eq).eqTrans
              ((poly_modPow_add q' F' R' S' N' G' d' f0' D' (monus r' (succ m'))
                hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk hd.wk.wk h2d.wk.wk).eqTrans
                (poly_modMul_congr q' F' R' S' N' G' d' hXD.wk.wk (.eqRefl _)))
          have hkill_r' : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx]
              jetAct q' F' R' S' N' z' (entry c' r') ≐ jetZero q' F' N' := by
            have hinst : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx] _ := Prf.allE r' hkill.wk.wk
            simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_jetAct, subst_entry, subst_jetZero,
              Syn.subst_var, Syn.inst_zero, prti_subst_up_shift, Syn.subst_inst_shift] at hinst
            exact hinst.impE hr'.wk.wk
          have hz_emb : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx]
              jetAct q' F' R' S' N' z'
                (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' r')) ≐ jetZero q' F' N' :=
            (poly_towerEmbed_act q' F' R' S' N' G' d' W' a' z' (entry c' r')
              hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk haN.wk.wk).eqSymm.eqTrans
              ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hkill_r').eqTrans
                (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a'
                  hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk haN.wk.wk))
          have hP2 : (lt m' r' :: lt m' (succ r') :: Δ) ⊢[PRAAx]
              polyModMul q' F' R' S' N' G' d'
                (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' r'))
                (polyModPow q' F' R' S' N' G' d' f0' (r' + monus D' (succ m'))) ≐ jetZero q' F' N' := by
            refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _) hXpow).eqTrans ?_
            refine (prti_modMul_assoc_swap12 q' F' R' S' N' G' d' _
              (jetAct q' F' R' S' N' z' U0') _ hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk h2d.wk.wk).eqTrans ?_
            refine (poly_modMul_act_left q' F' R' S' N' G' d' z' U0' _
              hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk).eqTrans ?_
            refine (prti_modMul_act_right q' F' R' S' N' G' d' z' _ _
              hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk).eqSymm.eqTrans ?_
            exact (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
              ((poly_modMul_act_left q' F' R' S' N' G' d' z' _ _
                hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk).eqSymm.eqTrans
                ((poly_modMul_congr q' F' R' S' N' G' d' hz_emb (.eqRefl _)).eqTrans
                  (poly_modMul_zero_left q' F' R' S' N' G' d' _
                    hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk)))).eqTrans
              (poly_modMul_zero_right q' F' R' S' N' G' d' U0'
                hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk)
          exact hmul_dist.wk.wk.eqTrans ((jet_add_congr q' F' N' hP1 hP2).eqTrans
            (poly_add_zero q' F' N' _ pos.wk.wk
              (poly_modMul_red q' F' R' S' N' G' d' _ _ hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk)))
        · -- Case `m' = r'`: earlier terms vanish, leaving the exact `m'` term · `X^(D-1)`.
          have hmeq : ((m' ≐ r') :: lt m' (succ r') :: Δ) ⊢[PRAAx] m' ≐ r' := Prf.hyp0
          have hr'_le_m : ((m' ≐ r') :: lt m' (succ r') :: Δ) ⊢[PRAAx] le r' m' :=
            le_congr (.eqRefl r') hmeq.eqSymm (le_refl r')
          have hP1 := hprev.wk.wk.andE₁.impE hr'_le_m
          have hexp_eq : ((m' ≐ r') :: lt m' (succ r') :: Δ) ⊢[PRAAx]
              r' + monus D' (succ m') ≐ pred D' :=
            (congrAdd hmeq.eqSymm (.eqRefl _)).eqTrans (prti_lt_pred_of_lt m' D' hmD.wk.wk)
          have hP2 : ((m' ≐ r') :: lt m' (succ r') :: Δ) ⊢[PRAAx]
              polyModMul q' F' R' S' N' G' d'
                (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' r'))
                (polyModPow q' F' R' S' N' G' d' f0' (r' + monus D' (succ m'))) ≐
              polyModMul q' F' R' S' N' G' d'
                (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' m'))
                (polyModPow q' F' R' S' N' G' d' f0' (pred D')) :=
            poly_modMul_congr q' F' R' S' N' G' d'
              (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W')
                (entry_congr (.eqRefl c') hmeq.eqSymm))
              (poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl f0') hexp_eq)
          exact hmul_dist.wk.wk.eqTrans ((jet_add_congr q' F' N' hP1 hP2).eqTrans
            (poly_zero_add q' F' N' _ pos.wk.wk
              (poly_modMul_red q' F' R' S' N' G' d' _ _ hq.wk.wk hF.wk.wk hR.wk.wk hG.wk.wk)))
  exact himp.impE hrD

/-- Core annihilated injectivity: if `c_j` has degree `< a`, `z · c_j = 0` for all `j < D`,
and `Φ(c) ≡ 0 (mod G, T^N)`, then `c_j = 0` for all `j < D`. -/
theorem poly_towerEncode_zero_of_annihilated [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 W C c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (_hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (_hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c)
    (hkill : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift z)
        (entry (Syn.shift c) (var 0)) ≐
        jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N)))
    (hEnc0 : Γ ⊢[PRAAx] polyTowerEncode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
      f0 a W c D ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D c := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prti_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prti_le_two_mul_one_of_succ d a N hN
  have h2da : Γ ⊢[PRAAx] le (two * d + a) N := prti_le_two_mul_add_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prti_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le d) hdeg
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hXD := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN1
  have hpD_lt : Γ ⊢[PRAAx] lt (pred D) D :=
    lt_congr (.eqRefl (pred D)) (Common.pos_of_one_le hD).eqSymm (le_refl (succ (pred D)))
  have hXpD := poly_ramified_param_pow_lt q F R S N f0 a D z U0 (pred D)
    hq hF hR hf0 ha hD hU0 hN1 hpD_lt
  have ha_pD_eq : Γ ⊢[PRAAx] a + a * pred D ≐ d :=
    (by ipra_ring : Γ ⊢[PRAAx] a + a * pred D ≐ a * succ (pred D)).eqTrans
      (congrMul (.eqRefl a) (Common.pos_of_one_le hD).eqSymm)
  have hpD_mon_lt : Γ ⊢[PRAAx] lt (a * pred D) N :=
    lt_of_le_of_lt (le_congr (.eqRefl (a * pred D)) ha_pD_eq (le_add_left (a * pred D) a)) hdeg
  have hGpD : Γ ⊢[PRAAx] polyMonic q F R S N (jetPower q F R S N f0 (pred D)) (a * pred D) :=
    poly_monic_power q F R S N f0 a (pred D) hq hF hR hN0 hf0 hpD_mon_lt
  let w0 := polyRamifiedIndet q F R S N G d
  let H := polyModMul q F R S N G d f0 C
  have hw0_red : Γ ⊢[PRAAx] jetScale q F N one w0 ≐ w0 := poly_mod_red q F R S N G d _ hq hF hR hG
  have hM_red : Γ ⊢[PRAAx] jetScale q F N one H ≐ H := poly_modMul_red q F R S N G d f0 C hq hF hR hG
  have hw0_add : Γ ⊢[PRAAx] w0 ≐ jetAdd q F N W (polyNeg q F N H) :=
    (poly_add_sub_cancel q F N w0 H pos hw0_red hM_red).eqSymm.eqTrans
      (poly_sub_congr q F N hW_cong.eqSymm (.eqRefl H))
  let μ := Search.mu prtiZeroTest D (pairT c (jetZero q F N))
  have hsp := Search.search_spec (f := prtiZeroTest) (Γ := Γ) D zero (pairT c (jetZero q F N))
  refine .orE (lt_or_eq_of_le hsp.andE₁) ?_ ?_
  · have hlt : (lt μ D :: Γ) ⊢[PRAAx] lt μ D := Prf.hyp0
    have hprev : (lt μ D :: Γ) ⊢[PRAAx] polyTowerVecZeroFm q F N μ c :=
      prti_zeroMu_prefix q F N c D
    have hcm_eq0 : (lt μ D :: Γ) ⊢[PRAAx] entry c μ ≐ jetZero q F N := by
      have hmul0 : (lt μ D :: Γ) ⊢[PRAAx] polyModMul q F R S N G d
          (polyTowerEmbed q F R S N G d W a (entry c μ))
          (polyModPow q F R S N G d f0 (pred D)) ≐ jetZero q F N := by
        have hsweep := (poly_towerEncode_mul_pow_trunc q F R S N f0 a z U0 W C c D μ D
          hq.wk hF.wk hR.wk hf0.wk ha.wk hD.wk hU0.wk hN.wk hlt (le_refl D) hkill.wk hprev).andE₂.impE hlt
        exact hsweep.eqSymm.eqTrans
          ((poly_modMul_congr q F R S N G d hEnc0.wk (.eqRefl _)).eqTrans
            (poly_modMul_zero_left q F R S N G d _ hq.wk hF.wk hR.wk hG.wk))
      have hcm_tr : (lt μ D :: Γ) ⊢[PRAAx] polyTrunc q F N (entry c μ) a ≐ entry c μ :=
        poly_towerVecTrunc_at q F N a D c μ hc_tr.wk hlt
      have hcm_d : (lt μ D :: Γ) ⊢[PRAAx] polyTrunc q F N (entry c μ) d ≐ entry c μ :=
        poly_trunc_mono q F N (entry c μ) a d pos.wk hcm_tr haD.wk
      have hcm_w0 : (lt μ D :: Γ) ⊢[PRAAx] polyCompMod q F R S N G d (entry c μ) w0 a ≐ entry c μ :=
        (poly_compMod_mod_arg q F R S N G d (entry c μ) _ a hq.wk hF.wk hR.wk hG.wk).eqTrans
          ((poly_compMod_at_indet q F R S N G d (entry c μ) a hq.wk hF.wk hR.wk hG.wk hd.wk h2da.wk).eqTrans
            ((poly_mod_congr q F R S N G d hcm_tr).eqTrans
              (poly_mod_eq_self_of_trunc q F R S N G d (entry c μ) hq.wk hF.wk hR.wk hG.wk hcm_d)))
      let FQ := polyCompModFirstQuot q F R S N G d (entry c μ) W (polyNeg q F N H) a
      have hadd_f : (lt μ D :: Γ) ⊢[PRAAx] entry c μ ≐
          jetAdd q F N (polyTowerEmbed q F R S N G d W a (entry c μ))
            (polyModMul q F R S N G d (polyNeg q F N H) FQ) := by
        have htr : (lt μ D :: Γ) ⊢[PRAAx] _ := poly_trunc_add q F N _ _ d pos.wk
          (poly_towerEmbed_trunc q F R S N G d W a (entry c μ) hq.wk hF.wk hR.wk hG.wk)
          (poly_modMul_trunc q F R S N G d (polyNeg q F N H) FQ hq.wk hF.wk hR.wk hG.wk)
        exact hcm_w0.eqSymm.eqTrans
          ((poly_compMod_congr q F R S N G d (.eqRefl _) hw0_add.wk (.eqRefl a)).eqTrans
            ((poly_compMod_add_first q F R S N G d (entry c μ) W (polyNeg q F N H) a
              hq.wk hF.wk hR.wk hG.wk h2d.wk).eqTrans
              (poly_mod_eq_self_of_trunc q F R S N G d _ hq.wk hF.wk hR.wk hG.wk htr)))
      have hkill_m : (lt μ D :: Γ) ⊢[PRAAx] jetAct q F R S N z (entry c μ) ≐ jetZero q F N := by
        have hinst : (lt μ D :: Γ) ⊢[PRAAx] _ := Prf.allE μ hkill.wk
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_jetAct, subst_entry, subst_jetZero,
          Syn.subst_inst_shift] at hinst
        exact hinst.impE hlt
      have hFQ_kill : (lt μ D :: Γ) ⊢[PRAAx] jetAct q F R S N z FQ ≐ jetZero q F N :=
        (poly_compMod_firstQuot_act q F R S N G d z (entry c μ) W (polyNeg q F N H) a
          hq.wk hF.wk hR.wk hG.wk haN.wk).eqSymm.eqTrans
          ((poly_compMod_firstQuot_congr q F R S N G d hkill_m
            (.eqRefl W) (.eqRefl _) (.eqRefl a)).eqTrans
            (poly_compMod_firstQuot_zero_poly q F R S N G d W (polyNeg q F N H) a
              hq.wk hF.wk hR.wk hG.wk haN.wk))
      have hnegH_mul : (lt μ D :: Γ) ⊢[PRAAx]
          polyModMul q F R S N G d (polyModMul q F R S N G d (polyNeg q F N H) FQ)
            (polyModPow q F R S N G d f0 (pred D)) ≐ jetZero q F N := by
        have hDs : (lt μ D :: Γ) ⊢[PRAAx] D ≐ succ (pred D) := Common.pos_of_one_le hD.wk
        have hXD' : (lt μ D :: Γ) ⊢[PRAAx] polyModMul q F R S N G d f0
            (polyModPow q F R S N G d f0 (pred D)) ≐ jetAct q F R S N z U0 :=
          (poly_modMul_comm q F R S N G d f0 _ hq.wk hF.wk).eqTrans
            ((poly_modPow_succ q F R S N G d f0 (pred D)).eqSymm.eqTrans
              ((poly_modPow_congr q F R S N G d (.eqRefl f0) hDs.eqSymm).eqTrans hXD.wk))
        have hH_red : (lt μ D :: Γ) ⊢[PRAAx] _ := poly_modMul_red q F R S N G d f0 C hq.wk hF.wk hR.wk hG.wk
        refine (poly_modMul_congr q F R S N G d
          (poly_modMul_neg_left q F R S N G d H FQ hq.wk hF.wk hR.wk hG.wk hH_red) (.eqRefl _)).eqTrans ?_
        refine (poly_modMul_neg_left q F R S N G d
          (polyModMul q F R S N G d H FQ) _ hq.wk hF.wk hR.wk hG.wk
          (poly_modMul_red q F R S N G d H FQ hq.wk hF.wk hR.wk hG.wk)).eqTrans ?_
        have hcore : (lt μ D :: Γ) ⊢[PRAAx] polyModMul q F R S N G d (polyModMul q F R S N G d H FQ)
            (polyModPow q F R S N G d f0 (pred D)) ≐ jetZero q F N :=
          (poly_modMul_congr q F R S N G d
            (poly_modMul_assoc q F R S N G d f0 C FQ hq.wk hF.wk hR.wk hG.wk h2d.wk) (.eqRefl _)).eqTrans
            ((poly_modMul_congr q F R S N G d
              (poly_modMul_comm q F R S N G d f0 (polyModMul q F R S N G d C FQ) hq.wk hF.wk) (.eqRefl _)).eqTrans
              ((poly_modMul_assoc q F R S N G d (polyModMul q F R S N G d C FQ) f0 _
                hq.wk hF.wk hR.wk hG.wk h2d.wk).eqTrans
                ((poly_modMul_congr q F R S N G d (.eqRefl _) hXD').eqTrans
                  ((prti_modMul_act_right q F R S N G d z _ U0 hq.wk hF.wk hR.wk hG.wk).eqTrans
                    ((jet_act_congr q F R S N (.eqRefl z)
                      (poly_modMul_assoc q F R S N G d C FQ U0 hq.wk hF.wk hR.wk hG.wk h2d.wk)).eqTrans
                      ((prti_modMul_act_right q F R S N G d z C _ hq.wk hF.wk hR.wk hG.wk).eqSymm.eqTrans
                        ((poly_modMul_congr q F R S N G d (.eqRefl C)
                          ((poly_modMul_act_left q F R S N G d z FQ U0 hq.wk hF.wk hR.wk hG.wk).eqSymm.eqTrans
                            ((poly_modMul_congr q F R S N G d hFQ_kill (.eqRefl U0)).eqTrans
                              (poly_modMul_zero_left q F R S N G d U0 hq.wk hF.wk hR.wk hG.wk)))).eqTrans
                          (poly_modMul_zero_right q F R S N G d C hq.wk hF.wk hR.wk hG.wk))))))))
        exact (poly_neg_congr q F N hcore).eqTrans (poly_neg_zero q F N pos.wk)
      have hcm_mod0 : (lt μ D :: Γ) ⊢[PRAAx] polyModMul q F R S N G d (entry c μ)
          (polyModPow q F R S N G d f0 (pred D)) ≐ jetZero q F N :=
        (poly_modMul_congr q F R S N G d hadd_f (.eqRefl _)).eqTrans
          ((poly_modMul_add_left q F R S N G d _ _ _ hq.wk hF.wk hR.wk hG.wk).eqTrans
            ((jet_add_congr q F N hmul0 hnegH_mul).eqTrans
              (poly_add_zero q F N (jetZero q F N) pos.wk (poly_zero_red q F N))))
      have hXpD_tr : (lt μ D :: Γ) ⊢[PRAAx] polyTrunc q F N (jetPower q F R S N f0 (pred D)) (d + zero) ≐
          jetPower q F R S N f0 (pred D) :=
        (poly_trunc_congr q F N (.eqRefl _) (add_zero d)).eqTrans
          (poly_trunc_mono q F N _ (succ (a * pred D)) d pos.wk
            (poly_trunc_power_succ q F R S N f0 a (pred D) hq.wk hF.wk hR.wk hf0.wk.andE₂.andE₁)
            (le_congr (by ipra_ring : (lt μ D :: Γ) ⊢[PRAAx] one + a * pred D ≐ succ (a * pred D))
              ha_pD_eq.wk (add_le_add_right (a * pred D) ha.wk)))
      have hcm_d0 : (lt μ D :: Γ) ⊢[PRAAx] polyTrunc q F N (entry c μ) (d + zero) ≐ entry c μ :=
        (poly_trunc_congr q F N (.eqRefl _) (add_zero d)).eqTrans hcm_d
      have hddN : (lt μ D :: Γ) ⊢[PRAAx] le ((d + zero) + (d + zero)) N := prti_le_dd_of_two_mul d N h2d.wk
      have hjet_tr : (lt μ D :: Γ) ⊢[PRAAx] polyTrunc q F N
          (jetMul q F R S N (entry c μ) (jetPower q F R S N f0 (pred D))) d ≐
          jetMul q F R S N (entry c μ) (jetPower q F R S N f0 (pred D)) :=
        (poly_trunc_congr q F N (.eqRefl _) ha_pD_eq.wk.eqSymm).eqTrans
          (poly_trunc_mul_succ_right q F R S N (entry c μ) (jetPower q F R S N f0 (pred D))
            a (a * pred D) pos.wk hcm_tr
            (poly_trunc_power_succ q F R S N f0 a (pred D) hq.wk hF.wk hR.wk hf0.wk.andE₂.andE₁))
      have hjet0 : (lt μ D :: Γ) ⊢[PRAAx]
          jetMul q F R S N (entry c μ) (jetPower q F R S N f0 (pred D)) ≐
          jetZero q F N :=
        (poly_mod_eq_self_of_trunc q F R S N G d _ hq.wk hF.wk hR.wk hG.wk hjet_tr).eqSymm.eqTrans
          ((poly_mod_mul_eq_modMul q F R S N G d (entry c μ)
            (jetPower q F R S N f0 (pred D)) zero zero hq.wk hF.wk hR.wk hG.wk hcm_d0 hXpD_tr hddN).eqTrans
            ((poly_modMul_congr q F R S N G d (.eqRefl _) hXpD.wk.eqSymm).eqTrans hcm_mod0))
      have hsum0 : (lt μ D :: Γ) ⊢[PRAAx] jetAdd q F N
          (jetMul q F R S N (entry c μ) (jetPower q F R S N f0 (pred D)))
          (jetZero q F N) ≐ jetZero q F N :=
        (poly_add_zero q F N _ pos.wk (poly_mul_red q F R S N _ _ pos.wk)).eqTrans hjet0
      exact (poly_div_unique_zero q F R S N (entry c μ)
        (jetPower q F R S N f0 (pred D)) (jetZero q F N) a (a * pred D)
        hq.wk hF.wk hR.wk hGpD.wk hcm_tr (poly_trunc_zero q F N (a * pred D) pos.wk)
        (le_congr ha_pD_eq.wk.eqSymm (.eqRefl N) (le_of_lt hdeg.wk)) hsum0).andE₁
    have h1 : (lt μ D :: Γ) ⊢[PRAAx] eqb (entry c μ) (jetZero q F N) ≐ one := eqb_of_eq hcm_eq0
    have h0 : (lt μ D :: Γ) ⊢[PRAAx] eqb (entry c μ) (jetZero q F N) ≐ zero :=
      (prti_zeroTest_eval c (jetZero q F N) μ).eqSymm.eqTrans (hsp.wk.andE₂.andE₁.impE hlt)
    exact .botE _ (succ_ne_zero (h1.eqSymm.eqTrans h0))
  · exact prti_zeroMu_eq_implies_zero q F N c D Prf.hyp0

/-- **Sharp General Injectivity (Zero Form)**:
Whenever `z^k = 0`, `c` has degree `< a` coordinates, and `Φ(c) ≡ 0 (mod f0^D - z · U0)`,
every coordinate `c_j` (`j < D`) is `jetZero` — no extra division hypothesis required! -/
theorem poly_towerEncode_injective_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c)
    (hEnc0 : Γ ⊢[PRAAx] polyTowerEncode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
      f0 a W c D ≐ jetZero q F N) :
    Γ ⊢[PRAAx] polyTowerVecZeroFm q F N D c := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  dsimp only [G, d] at hG
  have himp (t : PTm n) : Γ ⊢[PRAAx] le t k ⟶
      prtiAnnihMu q F R S N (coeffPower q F R S z (monus k t)) c D ≐ D := by
    ipra_induct t using [subst_prtiAnnihMu, subst_coeffPower, PTm.subst_monus]
    · ipra_enter [_h0] with [hz] using [subst_prtiAnnihMu, subst_coeffPower, PTm.subst_monus, subst_coeffZero]
      refine prti_annihMu_eq_of_all q F R S N (coeffPower q F R S z (monus k zero)) c D ?_
      ipra_enter [hj] with [hz] using [subst_jetAct, subst_coeffPower, PTm.subst_monus,
        subst_entry, subst_jetZero, subst_coeffZero]
      ipra_scope j sh Δ shifting [q, F, R, S, N, z, k, c, D]
      exact (jet_act_congr q' F' R' S' N'
        ((coeff_power_congr q' F' R' S' (.eqRefl z') (monus_zero k')).eqTrans hz) (.eqRefl _)).eqTrans
        (poly_act_zero_coeff q' F' R' S' N' _)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hf0, ha, hD, haN, hU0, hN, hW, hC, hW_cong, hc_tr, hEnc0] using
        [subst_prtiAnnihMu, subst_coeffPower, PTm.subst_monus, subst_polyRamifiedMod, PTm.subst_mul,
          subst_polyMonic, subst_polyTrunc, subst_jetAdd, subst_polyRamifiedIndet, subst_polyModMul,
          subst_polyTowerEncode, subst_jetZero, subst_polyTowerVecTruncFm]
      ipra_enter [ht'] with [ih, pos, hq, hF, hR, hG, hf0, ha, hD, haN, hU0, hN, hW, hC, hW_cong, hc_tr, hEnc0] using
        [subst_prtiAnnihMu, subst_coeffPower, PTm.subst_monus, subst_polyRamifiedMod, PTm.subst_mul,
          subst_polyMonic, subst_polyTrunc, subst_jetAdd, subst_polyRamifiedIndet, subst_polyModMul,
          subst_polyTowerEncode, subst_jetZero, subst_polyTowerVecTruncFm]
      ipra_scope t' sh Δ shifting [q, F, R, S, N, f0, a, z, k, U0, W, C, c, D]
      let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
      let d' := a' * D'
      have hprev : Δ ⊢[PRAAx]
          prtiAnnihMu q' F' R' S' N' (coeffPower q' F' R' S' z' (monus k' t')) c' D' ≐ D' :=
        ih.impE (le_trans (le_succ_self t') ht')
      let s := monus k' (succ t')
      let zp := coeffPower q' F' R' S' z' s
      let cv := polyTowerVecAct q' F' R' S' N' zp D' c'
      have hsucc_eq : Δ ⊢[PRAAx] succ (monus k' (succ t')) ≐ monus k' t' := by
        have hm1 := prti_add_monus (succ t') k' ht'
        have hm2 := prti_add_monus t' k' (le_trans (le_succ_self t') ht')
        have hsum : Δ ⊢[PRAAx] t' + succ (monus k' (succ t')) ≐ t' + monus k' t' :=
          (by ipra_ring : Δ ⊢[PRAAx] t' + succ (monus k' (succ t')) ≐ succ t' + monus k' (succ t')).eqTrans
            (hm1.eqTrans hm2.eqSymm)
        exact add_left_cancel hsum
      have hcv_tr : Δ ⊢[PRAAx] polyTowerVecTruncFm q' F' N' a' D' cv :=
        poly_towerVecAct_trunc q' F' R' S' N' zp a' D' c' pos hc_tr
      have hcv_kill : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D') ⟶
          jetAct (Syn.shift q') (Syn.shift F') (Syn.shift R') (Syn.shift S') (Syn.shift N') (Syn.shift z')
            (entry (Syn.shift cv) (var 0)) ≐
            jetZero (Syn.shift q') (Syn.shift F') (Syn.shift N')) := by
        dsimp only [cv, zp, s]
        dsimp only [Δ] at hprev hsucc_eq ⊢
        ipra_enter [hj] with [pos, hq, hF, hR, hprev, hsucc_eq] using
          [subst_jetAct, subst_polyTowerVecAct, subst_coeffPower, PTm.subst_monus,
            subst_entry, subst_jetZero, subst_prtiAnnihMu]
        ipra_scope j sh2 Δ2 shifting [q', F', R', S', N', z', k', D', t', c']
        let s' := monus k'' (succ t'')
        let zp' := coeffPower q'' F'' R'' S'' z'' s'
        have hstep_prev := prti_annihMu_at q'' F'' R'' S'' N''
          (coeffPower q'' F'' R'' S'' z'' (monus k'' t'')) c'' D'' j hprev hj
        exact (jet_act_congr q'' F'' R'' S'' N'' (.eqRefl z'')
          (poly_towerVecAct_at q'' F'' R'' S'' N'' zp' D'' c'' j hj)).eqTrans
          ((jet_act_pair q'' F'' R'' S'' N'' z'' zp' (entry c'' j) hq hF hR).eqTrans
            ((jet_act_congr q'' F'' R'' S'' N''
              ((coeff_mul_comm q'' F'' R'' S'' z'' zp' pos hF).eqTrans
                ((coeff_power_succ q'' F'' R'' S'' z'' s').eqSymm.eqTrans
                  (coeff_power_congr q'' F'' R'' S'' (.eqRefl z'') hsucc_eq))) (.eqRefl _)).eqTrans
              hstep_prev))
      have hcv_enc0 : Δ ⊢[PRAAx] polyTowerEncode q' F' R' S' N' G' d' f0' a' W' cv D' ≐ jetZero q' F' N' :=
        (poly_towerEncode_act q' F' R' S' N' G' d' f0' a' W' zp c' D' D'
          hq hF hR hG haN (le_refl D')).eqTrans
          ((jet_act_congr q' F' R' S' N' (.eqRefl zp) hEnc0).eqTrans
            (poly_act_zero_poly q' F' R' S' N' zp pos))
      have hcv_zero := poly_towerEncode_zero_of_annihilated q' F' R' S' N' f0' a' z' U0' W' C' cv D'
        hq hF hR hf0 ha hD hU0 hN hW hC hW_cong hcv_tr hcv_kill hcv_enc0
      refine prti_annihMu_eq_of_all q' F' R' S' N' zp c' D' ?_
      dsimp only [cv, zp, s] at hcv_zero ⊢
      ipra_enter [hj] with [hcv_zero] using
        [subst_jetAct, subst_polyTowerVecAct, subst_coeffPower, PTm.subst_monus,
          subst_entry, subst_jetZero, subst_polyTowerVecZeroFm]
      ipra_scope j sh2 Δ2 shifting [q', F', R', S', N', z', k', D', t', c']
      let s' := monus k'' (succ t'')
      let zp' := coeffPower q'' F'' R'' S'' z'' s'
      exact (poly_towerVecAct_at q'' F'' R'' S'' N'' zp' D'' c'' j hj).eqSymm.eqTrans
        (poly_towerVecZero_of_fm q'' F'' N'' D'' _ j hcv_zero hj)
  have hk_top := (himp k).impE (le_refl k)
  ipra_enter [hj] with [hk_top, pos, hq, hF, hR, hc_tr] using
    [subst_polyTowerVecZeroFm, subst_entry, subst_jetZero, subst_prtiAnnihMu,
      subst_coeffPower, PTm.subst_monus, subst_polyTowerVecTruncFm]
  ipra_scope j sh Δ shifting [q, F, R, S, N, f0, a, z, k, U0, W, C, c, D]
  have hz_unit := prti_annihMu_at q' F' R' S' N'
    (coeffPower q' F' R' S' z' (monus k' k')) c' D' j hk_top hj
  have hcj_red : Δ ⊢[PRAAx] jetScale q' F' N' one (entry c' j) ≐ entry c' j :=
    poly_red_of_trunc q' F' N' (entry c' j) a' pos (poly_towerVecTrunc_at q' F' N' a' D' c' j hc_tr hj)
  have hpow0 : Δ ⊢[PRAAx] coeffPower q' F' R' S' z' (monus k' k') ≐ coeffUnit q' F' R' S' :=
    (coeff_power_congr q' F' R' S' (.eqRefl z') (monus_self k')).eqTrans
      (coeff_power_zero q' F' R' S' z')
  have hact_unit : Δ ⊢[PRAAx] jetAct q' F' R' S' N' (coeffUnit q' F' R' S') (entry c' j) ≐
      entry c' j :=
    (poly_act_unit_coeff q' F' R' S' N' (entry c' j) hq hF hR).eqTrans hcj_red
  exact hact_unit.eqSymm.eqTrans
    ((jet_act_congr q' F' R' S' N' hpow0.eqSymm (.eqRefl _)).eqTrans hz_unit)

/-- **Two-vector Injectivity of `Φ`**:
If `c1, c2 ∈ E^D` have coordinates `< a` and encode equal elements modulo `(f0^D - z · U0, T^N)`,
then `c1` and `c2` agree entrywise at every `j < D`. -/
theorem poly_towerEncode_injective [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C c1 c2 D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hc1_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c1)
    (hc2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c2)
    (hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
      f0 a W c1 D ≐
      polyTowerEncode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 a W c2 D) :
    Γ ⊢[PRAAx] polyTowerVecEqFm D c1 c2 := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let diff := polyTowerVecSub q F N D c1 c2
  have hdiff_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D diff :=
    poly_towerVecSub_trunc q F N a D c1 c2 pos hc1_tr hc2_tr
  have hdiff0 : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W diff D ≐ jetZero q F N :=
    (poly_towerEncode_sub q F R S N G d f0 a W c1 c2 D D hq hF hR hG haN (le_refl D)).eqTrans
      ((poly_sub_congr q F N hEq (.eqRefl _)).eqTrans
        (poly_sub_self q F N _ pos (poly_towerEncode_red q F R S N G d f0 a W c2 D hq hF hR hG)))
  have hvec0 := poly_towerEncode_injective_zero q F R S N f0 a z k U0 W C diff D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hdiff_tr hdiff0
  dsimp only [diff] at hvec0
  ipra_enter [hj] with [pos, hc1_tr, hc2_tr, hvec0] using
    [subst_polyTowerVecEqFm, subst_entry, subst_polyTowerVecZeroFm, subst_polyTowerVecSub]
  ipra_scope j sh Δ shifting [q, F, R, S, N, a, D, c1, c2]
  have h1_red := poly_red_of_trunc q' F' N' (entry c1' j) a' pos
    (poly_towerVecTrunc_at q' F' N' a' D' c1' j hc1_tr hj)
  have h2_red := poly_red_of_trunc q' F' N' (entry c2' j) a' pos
    (poly_towerVecTrunc_at q' F' N' a' D' c2' j hc2_tr hj)
  have hsub0 : Δ ⊢[PRAAx] polySub q' F' N' (entry c1' j) (entry c2' j) ≐ jetZero q' F' N' :=
    (poly_towerVecSub_at q' F' N' D' c1' c2' j hj).eqSymm.eqTrans
      (poly_towerVecZero_of_fm q' F' N' D' (polyTowerVecSub q' F' N' D' c1' c2') j hvec0 hj)
  exact prti_eq_of_sub_zero q' F' N' (entry c1' j) (entry c2' j) pos h1_red h2_red hsub0

/-- **Exact Left-Inverse Theorem (`Ψ ∘ Φ = id`)**:
Decoding `Φ(c)` recovers `c` entrywise for every truncated vector `c ∈ E^D`. -/
theorem poly_towerDecode_encode [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (polyTowerEncode q F R S N G d f0 a W c D) D k)
      c := by
  intro G d
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let P := polyTowerEncode q F R S N G d f0 a W c D
  have hPsi_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P D k
    hq hF hR hG hf0).andE₁
  have hEnc_dec := poly_towerEncode_decode q F R S N f0 a z k U0 W C P D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hP_mod : Γ ⊢[PRAAx] polyMod q F R S N G d P ≐ P :=
    poly_mod_eq_self_of_trunc q F R S N G d P hq hF hR hG
      (poly_towerEncode_trunc q F R S N G d f0 a W c D hq hF hR hG)
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C _ c D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hPsi_tr hc_tr (hEnc_dec.eqTrans hP_mod)

theorem poly_towerDecode_add [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C P1 P2 D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (jetAdd q F N P1 P2) D k)
      (polyTowerVecAdd q F N D
        (polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k)
        (polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k)) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let vsum := polyTowerDecode q F R S N G d f0 a z U0 W C (jetAdd q F N P1 P2) D k
  let v1 := polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k
  let v2 := polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k
  have hvsum_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C (jetAdd q F N P1 P2) D k
    hq hF hR hG hf0).andE₁
  have hv1_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P1 D k
    hq hF hR hG hf0).andE₁
  have hv2_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P2 D k
    hq hF hR hG hf0).andE₁
  have hadd_tr := poly_towerVecAdd_trunc q F N a D v1 v2 pos hv1_tr hv2_tr
  have hencL := poly_towerEncode_decode q F R S N f0 a z k U0 W C (jetAdd q F N P1 P2) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc1 := poly_towerEncode_decode q F R S N f0 a z k U0 W C P1 D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc2 := poly_towerEncode_decode q F R S N f0 a z k U0 W C P2 D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W vsum D ≐
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecAdd q F N D v1 v2) D :=
    hencL.eqTrans ((poly_mod_add q F R S N G d P1 P2 hq hF hR hG).eqTrans
      ((jet_add_congr q F N henc1.eqSymm henc2.eqSymm).eqTrans
        (poly_towerEncode_add q F R S N G d f0 a W v1 v2 D D hq hF hR hG haN (le_refl D)).eqSymm))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C vsum _ D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hvsum_tr hadd_tr hEq

theorem poly_towerDecode_act [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C c P D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C)) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (jetAct q F R S N c P) D k)
      (polyTowerVecAct q F R S N c D (polyTowerDecode q F R S N G d f0 a z U0 W C P D k)) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let vL := polyTowerDecode q F R S N G d f0 a z U0 W C (jetAct q F R S N c P) D k
  let vP := polyTowerDecode q F R S N G d f0 a z U0 W C P D k
  have hvL_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C (jetAct q F R S N c P) D k
    hq hF hR hG hf0).andE₁
  have hvP_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P D k
    hq hF hR hG hf0).andE₁
  have hact_tr := poly_towerVecAct_trunc q F R S N c a D vP pos hvP_tr
  have hencL := poly_towerEncode_decode q F R S N f0 a z k U0 W C (jetAct q F R S N c P) D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hencP := poly_towerEncode_decode q F R S N f0 a z k U0 W C P D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hEq : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W vL D ≐
      polyTowerEncode q F R S N G d f0 a W (polyTowerVecAct q F R S N c D vP) D :=
    hencL.eqTrans ((poly_mod_act q F R S N G d c P hq hF hR hG).eqTrans
      ((jet_act_congr q F R S N (.eqRefl c) hencP.eqSymm).eqTrans
        (poly_towerEncode_act q F R S N G d f0 a W c vP D D hq hF hR hG haN (le_refl D)).eqSymm))
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C vL _ D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hvL_tr hact_tr hEq

theorem poly_towerDecode_embed [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C e D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (he : Γ ⊢[PRAAx] polyTrunc q F N e a ≐ e) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (polyTowerEmbed q F R S N G d W a e) D k)
      (polyTowerVecSingle q F N D zero e) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let svec := polyTowerVecSingle q F N D zero e
  have hsvec_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D svec := by
    dsimp only [svec]
    ipra_enter [hj] with [pos, he] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecSingle, subst_polyTrunc, subst_entry]
    ipra_scope j sh Δ shifting [q, F, N, a, D, e]
    refine (poly_trunc_congr q' F' N' (poly_towerVecSingle_at q' F' N' D' zero e' j hj) (.eqRefl a')).eqTrans ?_
    refine (poly_trunc_scale q' F' N' (eqb j zero) e' a' pos he).eqTrans ?_
    exact (poly_towerVecSingle_at q' F' N' D' zero e' j hj).eqSymm
  have h0ltD : Γ ⊢[PRAAx] lt zero D := hD
  have hsvec_enc : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W svec D ≐
      polyTowerEmbed q F R S N G d W a e :=
    (poly_towerEncode_single q F R S N G d f0 a W D zero e D hq hF hR hG haN
      (poly_red_of_trunc q F N e a pos he) h0ltD (le_refl D)).eqTrans
      ((poly_modMul_congr q F R S N G d (.eqRefl _)
        (poly_modPow_zero_of_one q F R S N G d f0 hq hF hR hG hd)).eqTrans
        ((poly_modMul_unit_right q F R S N G d _ hq hF hR hG hd).eqTrans
          (poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
            (poly_towerEmbed_trunc q F R S N G d W a e hq hF hR hG))))
  have henc := poly_towerEncode_decode q F R S N f0 a z k U0 W C
    (polyTowerEmbed q F R S N G d W a e) D hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hL_mod : Γ ⊢[PRAAx] polyMod q F R S N G d (polyTowerEmbed q F R S N G d W a e) ≐
      polyTowerEmbed q F R S N G d W a e :=
    poly_mod_eq_self_of_trunc q F R S N G d _ hq hF hR hG
      (poly_towerEmbed_trunc q F R S N G d W a e hq hF hR hG)
  have hv_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C
    (polyTowerEmbed q F R S N G d W a e) D k hq hF hR hG hf0).andE₁
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C _ svec D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hv_tr hsvec_tr
    (henc.eqTrans (hL_mod.eqTrans hsvec_enc.eqSymm))

theorem poly_towerDecode_param_pow [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 W C r D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hrD : Γ ⊢[PRAAx] lt r D) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyTowerVecEqFm D
      (polyTowerDecode q F R S N G d f0 a z U0 W C (polyModPow q F R S N G d f0 r) D k)
      (polyTowerVecSingle q F N D r (jetUnit q F R S N)) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let svec := polyTowerVecSingle q F N D r (jetUnit q F R S N)
  have hu_tr : Γ ⊢[PRAAx] polyTrunc q F N (jetUnit q F R S N) a ≐ jetUnit q F R S N :=
    poly_trunc_unit q F R S N a hq hF hR ha
  have hsvec_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D svec := by
    dsimp only [svec]
    ipra_enter [hj] with [pos, hu_tr] using
      [subst_polyTowerVecTruncFm, subst_polyTowerVecSingle, subst_polyTrunc, subst_entry, subst_jetUnit]
    ipra_scope j sh Δ shifting [q, F, R, S, N, a, r, D]
    refine (poly_trunc_congr q' F' N'
      (poly_towerVecSingle_at q' F' N' D' r' (jetUnit q' F' R' S' N') j hj) (.eqRefl a')).eqTrans ?_
    refine (poly_trunc_scale q' F' N' (eqb j r') (jetUnit q' F' R' S' N') a' pos hu_tr).eqTrans ?_
    exact (poly_towerVecSingle_at q' F' N' D' r' (jetUnit q' F' R' S' N') j hj).eqSymm
  have hsvec_enc : Γ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W svec D ≐
      polyModPow q F R S N G d f0 r :=
    (poly_towerEncode_single q F R S N G d f0 a W D r (jetUnit q F R S N) D hq hF hR hG haN
      (prti_unit_red q F R S N hq hF hR) hrD (le_refl D)).eqTrans
      ((poly_modMul_congr q F R S N G d
        (poly_towerEmbed_unit q F R S N G d W a hq hF hR hG hd ha haN) (.eqRefl _)).eqTrans
        ((poly_modMul_unit_left q F R S N G d _ hq hF hR hG hd).eqTrans
          (poly_modPow_mod q F R S N G d f0 r hq hF hR hG)))
  have henc := poly_towerEncode_decode q F R S N f0 a z k U0 W C
    (polyModPow q F R S N G d f0 r) D hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hL_mod : Γ ⊢[PRAAx] polyMod q F R S N G d (polyModPow q F R S N G d f0 r) ≐
      polyModPow q F R S N G d f0 r :=
    poly_modPow_mod q F R S N G d f0 r hq hF hR hG
  have hv_tr := (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C
    (polyModPow q F R S N G d f0 r) D k hq hF hR hG hf0).andE₁
  exact poly_towerEncode_injective q F R S N f0 a z k U0 W C _ svec D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong hv_tr hsvec_tr
    (henc.eqTrans (hL_mod.eqTrans hsvec_enc.eqSymm))

/-- Coordinate shift `c_0, ..., c_{D-2} ↦ (0, c_0, ..., c_{D-2})` representing multiplication by `X` before folding `X^D = z · U0`. -/
def polyTowerShiftVec (q F N D c : PTm n) : PTm n :=
  sequence (jetScale (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
      (monus one (eqb (var 0) zero))
      (entry (sndT (sndT (sndT (var 1)))) (pred (var 0))))
    D (pairT q (pairT F (pairT N c)))
omit [Coefficients] in
ipra_subst polyTowerShiftVec [subst_sequence, subst_jetScale, subst_eqb, subst_entry, PTm.subst_monus, PTm.subst_pred]

theorem poly_towerShiftVec_zero [ModularCoefficients] (q F N D c : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] entry (polyTowerShiftVec q F N D c) zero ≐ jetZero q F N := by
  refine (sequence_decode _ hD).eqTrans ?_
  ipra_eval [subst_jetScale, subst_eqb, subst_entry, PTm.subst_monus, PTm.subst_pred]
  exact (jet_scale_congr q F N
    (Common.eqb_compl_zero_of_eq (.eqRefl zero))
    (.eqRefl _)).eqTrans (prti_jet_scale_zero_scalar q F N _ pos)

theorem poly_towerShiftVec_succ (q F N D c j : PTm n) (hj : Γ ⊢[PRAAx] lt (succ j) D)
    (_pos : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] jetScale q F N one (entry c j) ≐ entry c j) :
    Γ ⊢[PRAAx] entry (polyTowerShiftVec q F N D c) (succ j) ≐ entry c j := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_jetScale, subst_eqb, subst_entry, PTm.subst_monus, PTm.subst_pred]
  have hm1 : Γ ⊢[PRAAx] monus one (eqb (succ j) zero) ≐ one :=
    Common.eqb_compl_one_of_ne (.impI ((Common.ne_of_lt (zero_lt_succ j)).wk.impE Prf.hyp0.eqSymm))
  exact (jet_scale_congr q F N hm1 (entry_congr (.eqRefl c) (pred_succ j))).eqTrans hc

/-- Shifting coordinates and folding the top term `X^D ≡ z · U0 (mod G)`:
`Φ(c, D) · X ≡ Φ(shiftVec(c), D) + z · (U0 · ι_E(c_{D-1})) (mod G, T^N)`. -/
theorem poly_towerEncode_mul_X [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z U0 W c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (haN : Γ ⊢[PRAAx] le a N)
    (hc_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D c) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c D) f0 ≐
      jetAdd q F N
        (polyTowerEncode q F R S N G d f0 a W (polyTowerShiftVec q F N D c) D)
        (jetAct q F R S N z (polyModMul q F R S N G d U0
          (polyTowerEmbed q F R S N G d W a (entry c (pred D))))) := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prti_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prti_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prti_lt_of_two_mul_add_one d N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have htop := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN
  let sc := polyTowerShiftVec q F N D c
  have hshift_eq (m : PTm n) : Γ ⊢[PRAAx] le (succ m) D ⟶
      polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c m) f0 ≐
      polyTowerEncode q F R S N G d f0 a W sc (succ m) := by
    dsimp only [sc]
    ipra_induct m using [subst_polyModMul, subst_polyTowerEncode, subst_polyTowerShiftVec]
    · ipra_enter [hm0] with [pos, hq, hF, hR, hG, haN] using
        [subst_polyModMul, subst_polyTowerEncode, subst_polyTowerShiftVec]
      have hL : _ ⊢[PRAAx] polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c zero) f0 ≐
          jetZero q F N :=
        (poly_modMul_congr q F R S N G d (poly_towerEncode_zero q F R S N G d f0 a W c) (.eqRefl f0)).eqTrans
          (poly_modMul_zero_left q F R S N G d f0 hq hF hR hG)
      have hsc0 : _ ⊢[PRAAx] entry sc zero ≐ jetZero q F N :=
        poly_towerShiftVec_zero q F N D c hm0 pos
      have hR' : _ ⊢[PRAAx] polyTowerEncode q F R S N G d f0 a W sc (succ zero) ≐ jetZero q F N :=
        (poly_towerEncode_succ q F R S N G d f0 a W sc zero).eqTrans
          ((jet_add_congr q F N (poly_towerEncode_zero q F R S N G d f0 a W sc)
            ((poly_modMul_congr q F R S N G d
              ((poly_towerEmbed_congr q F R S N G d a (.eqRefl W) hsc0).eqTrans
                (poly_towerEmbed_zero q F R S N G d W a hq hF hR hG haN))
              (.eqRefl _)).eqTrans
              (poly_modMul_zero_left q F R S N G d _ hq hF hR hG))).eqTrans
            (poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N)))
      exact hL.eqTrans hR'.eqSymm
    · ipra_step [ih] with [pos, hq, hF, hR, hG, h2d, haN, hc_tr] using
        [subst_polyModMul, subst_polyTowerEncode, subst_polyTowerShiftVec, subst_polyTowerVecTruncFm]
      ipra_enter [hm'] with [ih, pos, hq, hF, hR, hG, h2d, haN, hc_tr] using
        [subst_polyModMul, subst_polyTowerEncode, subst_polyTowerShiftVec, subst_polyTowerVecTruncFm]
      ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, c, D]
      let sc' := polyTowerShiftVec q' F' N' D' c'
      have hprev := ih.impE (le_trans (le_succ_self (succ m')) hm')
      have hm'_lt : Δ ⊢[PRAAx] lt m' D' := le_trans (le_succ_self (succ m')) hm'
      have hcm'_red : Δ ⊢[PRAAx] jetScale q' F' N' one (entry c' m') ≐ entry c' m' :=
        poly_red_of_trunc q' F' N' (entry c' m') a' pos (poly_towerVecTrunc_at q' F' N' a' D' c' m' hc_tr hm'_lt)
      have hsc_succ : Δ ⊢[PRAAx] entry sc' (succ m') ≐ entry c' m' :=
        poly_towerShiftVec_succ q' F' N' D' c' m' hm' pos hcm'_red
      have hstep_mul : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d'
            (polyModMul q' F' R' S' N' G' d' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' m'))
              (polyModPow q' F' R' S' N' G' d' f0' m')) f0' ≐
          polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry sc' (succ m')))
            (polyModPow q' F' R' S' N' G' d' f0' (succ m')) :=
        (poly_modMul_assoc q' F' R' S' N' G' d' _ _ f0' hq hF hR hG h2d).eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d'
            (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hsc_succ.eqSymm)
            (poly_modPow_succ q' F' R' S' N' G' d' f0' m').eqSymm)
      refine (poly_modMul_congr q' F' R' S' N' G' d'
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m') (.eqRefl f0')).eqTrans ?_
      refine (poly_modMul_add_left q' F' R' S' N' G' d' _ _ f0' hq hF hR hG).eqTrans ?_
      refine (jet_add_congr q' F' N' hprev hstep_mul).eqTrans ?_
      exact (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' sc' (succ m')).eqSymm
  have hDs : Γ ⊢[PRAAx] D ≐ succ (pred D) := Common.pos_of_one_le hD
  have hshift_top := (hshift_eq (pred D)).impE (le_congr hDs (.eqRefl D) (le_refl D))
  have hshift_top' : Γ ⊢[PRAAx]
      polyModMul q F R S N G d (polyTowerEncode q F R S N G d f0 a W c (pred D)) f0 ≐
      polyTowerEncode q F R S N G d f0 a W sc D :=
    hshift_top.eqTrans (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl sc) hDs.eqSymm)
  have htop_term : Γ ⊢[PRAAx]
      polyModMul q F R S N G d
        (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry c (pred D)))
          (polyModPow q F R S N G d f0 (pred D))) f0 ≐
      jetAct q F R S N z (polyModMul q F R S N G d U0
        (polyTowerEmbed q F R S N G d W a (entry c (pred D)))) :=
    (poly_modMul_assoc q F R S N G d _ _ f0 hq hF hR hG h2d).eqTrans
      ((poly_modMul_congr q F R S N G d (.eqRefl _)
        ((poly_modPow_succ q F R S N G d f0 (pred D)).eqSymm.eqTrans
          ((poly_modPow_congr q F R S N G d (.eqRefl f0) hDs.eqSymm).eqTrans htop))).eqTrans
        ((poly_modMul_comm q F R S N G d _ (jetAct q F R S N z U0) hq hF).eqTrans
          (poly_modMul_act_left q F R S N G d z U0 _ hq hF hR hG)))
  refine (poly_modMul_congr q F R S N G d
    (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl c) hDs) (.eqRefl f0)).eqTrans ?_
  refine (poly_modMul_congr q F R S N G d
    (poly_towerEncode_succ q F R S N G d f0 a W c (pred D)) (.eqRefl f0)).eqTrans ?_
  refine (poly_modMul_add_left q F R S N G d _ _ f0 hq hF hR hG).eqTrans ?_
  exact jet_add_congr q F N hshift_top' htop_term

/-! ## Section 4: Residue Projection, Ramified Kernel Lift, `jetMap` & Root Evaluation -/

/-- Under a coefficient ring homomorphism `φ` annihilating `z`, `jetMap φ N x` sends
`polyRamifiedMod f0 D z U0` to `(jetMap f0)^D` and commutes with projection onto
`(jetMap f0)^I` for any `I ≤ D`. -/
theorem poly_ramified_residue_proj [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a D I z U0 P : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hz0 : Γ ⊢[PRAAx] inst2 φ z x ≐ coeffZero q₂ F₂)
    (hf0 : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N f0 a)
    (hD : Γ ⊢[PRAAx] le one D) (hdeg : Γ ⊢[PRAAx] lt (a * D) N)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q₁ F₁ N U0 (a * D) ≐ U0)
    (hID : Γ ⊢[PRAAx] le I D) :
    let G := polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0
    let f0' := jetMap φ N x f0
    let G_I := jetPower q₂ F₂ R₂ S₂ N f0' I
    Γ ⊢[PRAAx]
      jetMap φ N x G ≐ jetPower q₂ F₂ R₂ S₂ N f0' D ⋏
      polyMod q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x (polyMod q₁ F₁ R₁ S₁ N G (a * D) P)) ≐
        polyMod q₂ F₂ R₂ S₂ N G_I (a * I) (jetMap φ N x P) := by
  intro G f0' G_I
  have pos₂ := le_trans Common.one_le_two hq₂
  have hf0' : Γ ⊢[PRAAx] polyMonic q₂ F₂ R₂ S₂ N f0' a :=
    jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hf0
  have hf0'D_tr : Γ ⊢[PRAAx] polyTrunc q₂ F₂ N (jetPower q₂ F₂ R₂ S₂ N f0' D) (succ (a * D)) ≐
      jetPower q₂ F₂ R₂ S₂ N f0' D :=
    poly_trunc_power_succ q₂ F₂ R₂ S₂ N f0' a D hq₂ hF₂ hR₂ hf0'.andE₂.andE₁
  have hmap_G : Γ ⊢[PRAAx] jetMap φ N x G ≐ jetPower q₂ F₂ R₂ S₂ N f0' D := by
    refine (jet_map_polySub φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N
      (jetPower q₁ F₁ R₁ S₁ N f0 D) (jetAct q₁ F₁ R₁ S₁ N z U0)
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans ?_
    refine (poly_sub_congr q₂ F₂ N
      (jet_map_power φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 D hφ)
      ((jet_map_jetAct φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N z U0 hφ).eqTrans
        ((jet_act_congr q₂ F₂ R₂ S₂ N hz0 (.eqRefl _)).eqTrans
          (poly_act_zero_coeff q₂ F₂ R₂ S₂ N _)))).eqTrans ?_
    exact poly_sub_zero q₂ F₂ N (jetPower q₂ F₂ R₂ S₂ N f0' D) pos₂
      (poly_red_of_trunc q₂ F₂ N _ (succ (a * D)) pos₂ hf0'D_tr)
  have hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G (a * D) :=
    poly_ramifiedMod_monic q₁ F₁ R₁ S₁ N f0 a D z U0 hq₁ hF₁ hR₁ hf0 hD hdeg hU0
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le (a * D)) hdeg
  have haI_lt : Γ ⊢[PRAAx] lt (a * I) N :=
    lt_of_le_of_lt (prti_mul_le_mul_left a I D hID) hdeg
  have hPD : Γ ⊢[PRAAx] polyMonic q₂ F₂ R₂ S₂ N (jetPower q₂ F₂ R₂ S₂ N f0' D) (a * D) :=
    poly_monic_power q₂ F₂ R₂ S₂ N f0' a D hq₂ hF₂ hR₂ hN0 hf0' hdeg
  have hGI : Γ ⊢[PRAAx] polyMonic q₂ F₂ R₂ S₂ N G_I (a * I) :=
    poly_monic_power q₂ F₂ R₂ S₂ N f0' a I hq₂ hF₂ hR₂ hN0 hf0' haI_lt
  have hH_tr : Γ ⊢[PRAAx] polyTrunc q₂ F₂ N (jetPower q₂ F₂ R₂ S₂ N f0' (monus D I))
      (succ (a * monus D I)) ≐ jetPower q₂ F₂ R₂ S₂ N f0' (monus D I) :=
    poly_trunc_power_succ q₂ F₂ R₂ S₂ N f0' a (monus D I) hq₂ hF₂ hR₂ hf0'.andE₂.andE₁
  have hsumD : Γ ⊢[PRAAx] I + monus D I ≐ D := prti_add_monus I D hID
  have hdeg_sum : Γ ⊢[PRAAx] a * D ≐ a * I + a * monus D I :=
    (congrMul (.eqRefl a) hsumD.eqSymm).eqTrans (by ipra_ring)
  have hfac : Γ ⊢[PRAAx] jetPower q₂ F₂ R₂ S₂ N f0' D ≐
      jetMul q₂ F₂ R₂ S₂ N G_I (jetPower q₂ F₂ R₂ S₂ N f0' (monus D I)) :=
    (poly_power_congr q₂ F₂ R₂ S₂ N (.eqRefl f0') hsumD.eqSymm).eqTrans
      (jet_power_add q₂ F₂ R₂ S₂ N f0' I (monus D I) hq₂ hF₂ hR₂)
  have hmap_G' : Γ ⊢[PRAAx] polyMod q₂ F₂ R₂ S₂ N (jetMap φ N x G) (a * D) (jetMap φ N x P) ≐
      polyMod q₂ F₂ R₂ S₂ N (jetPower q₂ F₂ R₂ S₂ N f0' D) (a * D) (jetMap φ N x P) := by
    have hG_map_mon : Γ ⊢[PRAAx] polyMonic q₂ F₂ R₂ S₂ N (jetMap φ N x G) (a * D) :=
      jet_map_polyMonic φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D)
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG
    have sp := poly_mod_spec_raw q₂ F₂ R₂ S₂ N (jetPower q₂ F₂ R₂ S₂ N f0' D) (a * D)
      (jetMap φ N x P) hq₂ hF₂ hR₂ hPD
    have hEq := sp.andE₂.andE₂.eqTrans
      (jet_add_congr q₂ F₂ N (jet_mul_congr q₂ F₂ R₂ S₂ N (.eqRefl _) hmap_G.eqSymm) (.eqRefl _))
    exact (poly_mod_unique q₂ F₂ R₂ S₂ N (jetMap φ N x G) _ _ (a * D) (jetMap φ N x P)
      hq₂ hF₂ hR₂ hG_map_mon sp.andE₁ sp.andE₂.andE₁ hEq).andE₂
  have hproj := poly_mod_of_mul_factor q₂ F₂ R₂ S₂ N (jetPower q₂ F₂ R₂ S₂ N f0' D) G_I
    (jetPower q₂ F₂ R₂ S₂ N f0' (monus D I)) (a * D) (a * I) (a * monus D I) (jetMap φ N x P)
    hq₂ hF₂ hR₂ hPD hGI hH_tr hdeg_sum hfac
  refine .andI hmap_G ?_
  exact (poly_mod_congr q₂ F₂ R₂ S₂ N G_I (a * I)
    ((jet_map_polyMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G (a * D) P
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans hmap_G')).eqTrans hproj

private def polyTowerKernelLowData (q F R S N G d f0 a W V0 D I H : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d f0)))
        (pairT (pairT a W) (pairT (pairT V0 D) (pairT I H)))
omit [Coefficients] in
ipra_subst polyTowerKernelLowData

private def polyTowerKernelLowStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT (fstT L)
  let ng := fstT (sndT L)
  jetZero (fstT qF) (sndT qF) (fstT ng)

private def polyTowerKernelLowStep : PTm 3 :=
  let L := fstT (var 2)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let ng := fstT (sndT L)
  let df0 := sndT (sndT L)
  let R1 := sndT (var 2)
  let aW := fstT R1
  let VDIH := sndT R1
  let VD := fstT VDIH
  let IH := sndT VDIH
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT ng
  let G := sndT ng
  let d := fstT df0
  let f0 := sndT df0
  let a := fstT aW
  let W := sndT aW
  let V0 := fstT VD
  let D := sndT VD
  let I := fstT IH
  let H := sndT IH
  jetAdd q F N (var 1)
    (polyModMul q F R S N G d (polyModPow q F R S N G d f0 (monus D I + var 0))
      (polyModMul q F R S N G d V0 (polyTowerEmbed q F R S N G d W a (entry H (var 0)))))

/-- Low-degree contribution `∑_{j < m} X^{D - I + j} · V0 · ι_E(H_j)` to the ramified kernel quotient. -/
def polyRamifiedKernelLow (q F R S N G d f0 a W V0 D I H m : PTm n) : PTm n :=
  ap2 (rec2 polyTowerKernelLowStart polyTowerKernelLowStep) m
    (polyTowerKernelLowData q F R S N G d f0 a W V0 D I H)
omit [Coefficients] in
ipra_subst polyRamifiedKernelLow [subst_ap2, subst_polyTowerKernelLowData]

theorem poly_ramifiedKernelLow_zero (q F R S N G d f0 a W V0 D I H : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H zero ≐ jetZero q F N := by
  refine (rec2_zero polyTowerKernelLowStart polyTowerKernelLowStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerKernelLowStart
    (polyTowerKernelLowData q F R S N G d f0 a W V0 D I H) ≐ _
  ipra_eval [inst1, polyTowerKernelLowStart, polyTowerKernelLowData, subst_jetZero]

theorem poly_ramifiedKernelLow_succ (q F R S N G d f0 a W V0 D I H m : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H (succ m) ≐
      jetAdd q F N (polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H m)
        (polyModMul q F R S N G d (polyModPow q F R S N G d f0 (monus D I + m))
          (polyModMul q F R S N G d V0 (polyTowerEmbed q F R S N G d W a (entry H m)))) := by
  refine (rec2_succ polyTowerKernelLowStart polyTowerKernelLowStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerKernelLowStep m
    (polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H m)
    (polyTowerKernelLowData q F R S N G d f0 a W V0 D I H) ≐ _
  ipra_eval [polyTowerKernelLowStep, polyTowerKernelLowData, subst_jetAdd, subst_polyModMul,
    subst_polyModPow, subst_polyTowerEmbed, subst_entry, PTm.subst_monus]

theorem poly_ramifiedKernelLow_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W V0 D I H m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H m) d ≐
      polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyTrunc, subst_polyRamifiedKernelLow]
  · exact (poly_trunc_congr q F N (poly_ramifiedKernelLow_zero q F R S N G d f0 a W V0 D I H) (.eqRefl d)).eqTrans
      ((poly_trunc_zero q F N d pos).eqTrans
        (poly_ramifiedKernelLow_zero q F R S N G d f0 a W V0 D I H).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyRamifiedKernelLow]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, V0, D, I, H]
    exact (poly_trunc_congr q' F' N'
      (poly_ramifiedKernelLow_succ q' F' R' S' N' G' d' f0' a' W' V0' D' I' H' m') (.eqRefl d')).eqTrans
      ((poly_trunc_add q' F' N' _ _ d' pos ih
        (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)).eqTrans
        (poly_ramifiedKernelLow_succ q' F' R' S' N' G' d' f0' a' W' V0' D' I' H' m').eqSymm)

private def polyTowerKernelHighData (q F R S N G d f0 a W I w : PTm n) : PTm n :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N G) (pairT d f0)))
        (pairT (pairT a W) (pairT I w))
omit [Coefficients] in
ipra_subst polyTowerKernelHighData

private def polyTowerKernelHighStart : PTm 1 :=
  let L := fstT (var 0)
  let qF := fstT (fstT L)
  let ng := fstT (sndT L)
  jetZero (fstT qF) (sndT qF) (fstT ng)

private def polyTowerKernelHighStep : PTm 3 :=
  let L := fstT (var 2)
  let qF := fstT (fstT L)
  let rs := sndT (fstT L)
  let ng := fstT (sndT L)
  let df0 := sndT (sndT L)
  let R1 := sndT (var 2)
  let aW := fstT R1
  let Iw := sndT R1
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let N := fstT ng
  let G := sndT ng
  let d := fstT df0
  let f0 := sndT df0
  let a := fstT aW
  let W := sndT aW
  let I := fstT Iw
  let w := sndT Iw
  jetAdd q F N (var 1)
    (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry w (I + var 0)))
      (polyModPow q F R S N G d f0 (var 0)))

/-- High-degree contribution `∑_{t < m} ι_E(w_{I+t}) · X^t` to the ramified kernel quotient. -/
def polyRamifiedKernelHigh (q F R S N G d f0 a W I w m : PTm n) : PTm n :=
  ap2 (rec2 polyTowerKernelHighStart polyTowerKernelHighStep) m
    (polyTowerKernelHighData q F R S N G d f0 a W I w)
omit [Coefficients] in
ipra_subst polyRamifiedKernelHigh [subst_ap2, subst_polyTowerKernelHighData]

theorem poly_ramifiedKernelHigh_zero (q F R S N G d f0 a W I w : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedKernelHigh q F R S N G d f0 a W I w zero ≐ jetZero q F N := by
  refine (rec2_zero polyTowerKernelHighStart polyTowerKernelHighStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerKernelHighStart
    (polyTowerKernelHighData q F R S N G d f0 a W I w) ≐ _
  ipra_eval [inst1, polyTowerKernelHighStart, polyTowerKernelHighData, subst_jetZero]

theorem poly_ramifiedKernelHigh_succ (q F R S N G d f0 a W I w m : PTm n) :
    Γ ⊢[PRAAx] polyRamifiedKernelHigh q F R S N G d f0 a W I w (succ m) ≐
      jetAdd q F N (polyRamifiedKernelHigh q F R S N G d f0 a W I w m)
        (polyModMul q F R S N G d (polyTowerEmbed q F R S N G d W a (entry w (I + m)))
          (polyModPow q F R S N G d f0 m)) := by
  refine (rec2_succ polyTowerKernelHighStart polyTowerKernelHighStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerKernelHighStep m
    (polyRamifiedKernelHigh q F R S N G d f0 a W I w m)
    (polyTowerKernelHighData q F R S N G d f0 a W I w) ≐ _
  ipra_eval [polyTowerKernelHighStep, polyTowerKernelHighData, subst_jetAdd, subst_polyModMul,
    subst_polyTowerEmbed, subst_polyModPow, subst_entry]

theorem poly_ramifiedKernelHigh_trunc [ModularCoefficients] [UnitalCoefficients]
    (q F R S N G d f0 a W I w m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d) :
    Γ ⊢[PRAAx] polyTrunc q F N (polyRamifiedKernelHigh q F R S N G d f0 a W I w m) d ≐
      polyRamifiedKernelHigh q F R S N G d f0 a W I w m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_polyTrunc, subst_polyRamifiedKernelHigh]
  · exact (poly_trunc_congr q F N (poly_ramifiedKernelHigh_zero q F R S N G d f0 a W I w) (.eqRefl d)).eqTrans
      ((poly_trunc_zero q F N d pos).eqTrans
        (poly_ramifiedKernelHigh_zero q F R S N G d f0 a W I w).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG] using [subst_polyTrunc, subst_polyRamifiedKernelHigh]
    ipra_scope m' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, I, w]
    exact (poly_trunc_congr q' F' N'
      (poly_ramifiedKernelHigh_succ q' F' R' S' N' G' d' f0' a' W' I' w' m') (.eqRefl d')).eqTrans
      ((poly_trunc_add q' F' N' _ _ d' pos ih
        (poly_modMul_trunc q' F' R' S' N' G' d' _ _ hq hF hR hG)).eqTrans
        (poly_ramifiedKernelHigh_succ q' F' R' S' N' G' d' f0' a' W' I' w' m').eqSymm)

/-- Constructive quotient witness `Q ∈ A` such that `P1 ≡ P2 + X^I · Q (mod G, T^N)`
whenever `P1 ≡ P2 (mod z, X^I)` via witness `H` of `Ψ(P1)_j - Ψ(P2)_j = z · H_j (j < I)`. -/
def polyRamifiedKernelQuot (q F R S N G d f0 a z U0 V0 W C P1 P2 D I H k : PTm n) : PTm n :=
  let v1 := polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k
  let v2 := polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k
  let w := polyTowerVecSub q F N D v1 v2
  jetAdd q F N
    (polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H I)
    (polyRamifiedKernelHigh q F R S N G d f0 a W I w (monus D I))
omit [Coefficients] in
ipra_subst polyRamifiedKernelQuot [subst_jetAdd, subst_polyRamifiedKernelLow,
  subst_polyRamifiedKernelHigh, subst_polyTowerVecSub, subst_polyTowerDecode, PTm.subst_monus]

theorem poly_ramified_kernel_lift [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 V0 W C P1 P2 D I H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hUV : Γ ⊢[PRAAx] polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) U0 V0 ≐
      jetUnit q F R S N)
    (hID : Γ ⊢[PRAAx] le I D)
    (hcong : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      polySub (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (entry (Syn.shift (polyTowerDecode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
          f0 a z U0 W C P1 D k)) (var 0))
        (entry (Syn.shift (polyTowerDecode q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D)
          f0 a z U0 W C P2 D k)) (var 0)) ≐
        jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift z)
          (entry (Syn.shift H) (var 0)))) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let Q := polyRamifiedKernelQuot q F R S N G d f0 a z U0 V0 W C P1 P2 D I H k
    Γ ⊢[PRAAx] polyTrunc q F N Q d ≐ Q ⋏
      polyMod q F R S N G d P1 ≐ jetAdd q F N (polyMod q F R S N G d P2)
        (polyModMul q F R S N G d (polyModPow q F R S N G d f0 I) Q) := by
  intro G d Q
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha haD
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prti_le_two_mul_of_add_one d (succ a) N hN
  have hN1 : Γ ⊢[PRAAx] le (two * d + one) N := prti_le_two_mul_one_of_succ d a N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prti_lt_of_two_mul_add_one d N hN1
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hXD := poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN1
  dsimp only [G, d] at hG hd h2d
  dsimp only at hXD
  let v1 := polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k
  let v2 := polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k
  let w := polyTowerVecSub q F N D v1 v2
  let XI := polyModPow q F R S N G d f0 I
  have hQ_tr : Γ ⊢[PRAAx] polyTrunc q F N Q d ≐ Q :=
    poly_trunc_add q F N _ _ d pos
      (poly_ramifiedKernelLow_trunc q F R S N G d f0 a W V0 D I H I hq hF hR hG)
      (poly_ramifiedKernelHigh_trunc q F R S N G d f0 a W I w (monus D I) hq hF hR hG)
  have hlow_eq (m : PTm n) : Γ ⊢[PRAAx] le m I ⟶
      polyModMul q F R S N G d XI (polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H m) ≐
      polyTowerEncode q F R S N G d f0 a W w m := by
    dsimp only [G, d, XI, w, v1, v2]
    ipra_induct m using [subst_polyModMul, subst_polyRamifiedKernelLow, subst_polyTowerEncode,
      subst_polyRamifiedMod, PTm.subst_mul, subst_polyModPow, subst_polyTowerVecSub, subst_polyTowerDecode]
    · ipra_enter [_h0] with [hq, hF, hR, hG] using
        [subst_polyModMul, subst_polyRamifiedKernelLow, subst_polyTowerEncode,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyModPow, subst_polyTowerVecSub, subst_polyTowerDecode]
      exact (poly_modMul_congr q F R S N G d (.eqRefl _)
        (poly_ramifiedKernelLow_zero q F R S N G d f0 a W V0 D I H)).eqTrans
        ((poly_modMul_zero_right q F R S N G d _ hq hF hR hG).eqTrans
          (poly_towerEncode_zero q F R S N G d f0 a W w).eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, haN, hID, hUV, hXD, hcong] using
        [subst_polyModMul, subst_polyRamifiedKernelLow, subst_polyTowerEncode,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyModPow, subst_polyTowerVecSub, subst_polyTowerDecode,
          subst_polyMonic, subst_jetAct, subst_polySub, subst_entry, subst_jetUnit]
      ipra_enter [hj] with [ih, pos, hq, hF, hR, hG, hd, h2d, haN, hID, hUV, hXD, hcong] using
        [subst_polyModMul, subst_polyRamifiedKernelLow, subst_polyTowerEncode,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyModPow, subst_polyTowerVecSub, subst_polyTowerDecode,
          subst_polyMonic, subst_jetAct, subst_polySub, subst_entry, subst_jetUnit]
      ipra_scope j sh Δ shifting [q, F, R, S, N, f0, a, z, U0, V0, W, C, P1, P2, D, I, H, k]
      let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
      let d' := a' * D'
      let v1' := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P1' D' k'
      let v2' := polyTowerDecode q' F' R' S' N' G' d' f0' a' z' U0' W' C' P2' D' k'
      let w' := polyTowerVecSub q' F' N' D' v1' v2'
      let XI' := polyModPow q' F' R' S' N' G' d' f0' I'
      have hprev := ih.impE (le_trans (le_succ_self j) hj)
      have hjD : Δ ⊢[PRAAx] lt j D' := lt_of_lt_of_le hj hID
      have hexp : Δ ⊢[PRAAx] I' + (monus D' I' + j) ≐ D' + j :=
        (add_assoc I' (monus D' I') j).eqSymm.eqTrans (congrAdd (prti_add_monus I' D' hID) (.eqRefl j))
      have hXpow : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' XI'
            (polyModPow q' F' R' S' N' G' d' f0' (monus D' I' + j)) ≐
          polyModMul q' F' R' S' N' G' d' (jetAct q' F' R' S' N' z' U0')
            (polyModPow q' F' R' S' N' G' d' f0' j) :=
        (poly_modPow_add q' F' R' S' N' G' d' f0' I' (monus D' I' + j) hq hF hR hG hd h2d).eqSymm.eqTrans
          ((poly_modPow_congr q' F' R' S' N' G' d' (.eqRefl f0') hexp).eqTrans
            ((poly_modPow_add q' F' R' S' N' G' d' f0' D' j hq hF hR hG hd h2d).eqTrans
              (poly_modMul_congr q' F' R' S' N' G' d' hXD (.eqRefl _))))
      have hwj : Δ ⊢[PRAAx] entry w' j ≐ jetAct q' F' R' S' N' z' (entry H' j) := by
        have hinst := Prf.allE j hcong
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_polySub, subst_entry, subst_jetAct,
          subst_polyTowerDecode, subst_polyRamifiedMod, PTm.subst_mul,
          Syn.subst_var, Syn.inst_zero, prti_subst_up_shift, Syn.subst_inst_shift] at hinst
        exact (poly_towerVecSub_at q' F' N' D' v1' v2' j hjD).eqTrans (hinst.impE hj)
      have hz_emb : Δ ⊢[PRAAx]
          polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry w' j) ≐
          jetAct q' F' R' S' N' z' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry H' j)) :=
        (poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hwj).eqTrans
          (poly_towerEmbed_act q' F' R' S' N' G' d' W' a' z' (entry H' j) hq hF hR hG haN)
      have hterm : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' XI'
            (polyModMul q' F' R' S' N' G' d'
              (polyModPow q' F' R' S' N' G' d' f0' (monus D' I' + j))
              (polyModMul q' F' R' S' N' G' d' V0'
                (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry H' j)))) ≐
          polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry w' j))
            (polyModPow q' F' R' S' N' G' d' f0' j) := by
        refine (poly_modMul_assoc q' F' R' S' N' G' d' XI' _ _ hq hF hR hG h2d).eqSymm.eqTrans ?_
        refine (poly_modMul_congr q' F' R' S' N' G' d' hXpow (.eqRefl _)).eqTrans ?_
        refine (poly_modMul_assoc q' F' R' S' N' G' d'
          (jetAct q' F' R' S' N' z' U0') (polyModPow q' F' R' S' N' G' d' f0' j) _
          hq hF hR hG h2d).eqTrans ?_
        refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
          (poly_modMul_comm q' F' R' S' N' G' d' _ _ hq hF)).eqTrans ?_
        refine (poly_modMul_assoc q' F' R' S' N' G' d'
          (jetAct q' F' R' S' N' z' U0') _ (polyModPow q' F' R' S' N' G' d' f0' j)
          hq hF hR hG h2d).eqSymm.eqTrans ?_
        refine poly_modMul_congr q' F' R' S' N' G' d' ?_ (.eqRefl _)
        refine (poly_modMul_assoc q' F' R' S' N' G' d'
          (jetAct q' F' R' S' N' z' U0') V0' _ hq hF hR hG h2d).eqSymm.eqTrans ?_
        refine (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_modMul_act_left q' F' R' S' N' G' d' z' U0' V0' hq hF hR hG).eqTrans
            (jet_act_congr q' F' R' S' N' (.eqRefl z') hUV)) (.eqRefl _)).eqTrans ?_
        refine (poly_modMul_act_left q' F' R' S' N' G' d' z' (jetUnit q' F' R' S' N') _
          hq hF hR hG).eqTrans ?_
        refine (jet_act_congr q' F' R' S' N' (.eqRefl z')
          ((poly_modMul_unit_left q' F' R' S' N' G' d' _ hq hF hR hG hd).eqTrans
            (poly_mod_eq_self_of_trunc q' F' R' S' N' G' d' _ hq hF hR hG
              (poly_towerEmbed_trunc q' F' R' S' N' G' d' W' a' (entry H' j) hq hF hR hG)))).eqTrans ?_
        exact hz_emb.eqSymm
      refine (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
        (poly_ramifiedKernelLow_succ q' F' R' S' N' G' d' f0' a' W' V0' D' I' H' j)).eqTrans ?_
      refine (poly_modMul_add_right q' F' R' S' N' G' d' XI' _ _ hq hF hR hG).eqTrans ?_
      exact (jet_add_congr q' F' N' hprev hterm).eqTrans
        (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' w' j).eqSymm
  have hhigh_eq (t : PTm n) : Γ ⊢[PRAAx]
      jetAdd q F N (polyTowerEncode q F R S N G d f0 a W w I)
        (polyModMul q F R S N G d XI (polyRamifiedKernelHigh q F R S N G d f0 a W I w t)) ≐
      polyTowerEncode q F R S N G d f0 a W w (I + t) := by
    dsimp only [G, d, XI]
    ipra_induct t using [subst_jetAdd, subst_polyTowerEncode, subst_polyModMul,
      subst_polyRamifiedKernelHigh, subst_polyRamifiedMod, PTm.subst_mul, subst_polyModPow]
    · have henc_red := poly_towerEncode_red q F R S N G d f0 a W w I hq hF hR hG
      refine (jet_add_congr q F N (.eqRefl _)
        ((poly_modMul_congr q F R S N G d (.eqRefl _)
          (poly_ramifiedKernelHigh_zero q F R S N G d f0 a W I w)).eqTrans
          (poly_modMul_zero_right q F R S N G d _ hq hF hR hG))).eqTrans ?_
      exact (poly_add_zero q F N _ pos henc_red).eqTrans
        (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl w) (add_zero I).eqSymm)
    · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d] using
        [subst_jetAdd, subst_polyTowerEncode, subst_polyModMul, subst_polyRamifiedKernelHigh,
          subst_polyRamifiedMod, PTm.subst_mul, subst_polyModPow, subst_polyMonic]
      ipra_scope t' sh Δ shifting [q, F, R, S, N, f0, a, z, U0, W, D, I, w]
      let G' := polyRamifiedMod q' F' R' S' N' f0' D' z' U0'
      let d' := a' * D'
      let XI' := polyModPow q' F' R' S' N' G' d' f0' I'
      have hterm : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' XI'
            (polyModMul q' F' R' S' N' G' d'
              (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry w' (I' + t')))
              (polyModPow q' F' R' S' N' G' d' f0' t')) ≐
          polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry w' (I' + t')))
            (polyModPow q' F' R' S' N' G' d' f0' (I' + t')) :=
        (prti_modMul_assoc_swap12 q' F' R' S' N' G' d' XI' _ _ hq hF hR hG h2d).eqTrans
          (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
            (poly_modPow_add q' F' R' S' N' G' d' f0' I' t' hq hF hR hG hd h2d).eqSymm)
      refine (jet_add_congr q' F' N' (.eqRefl _)
        ((poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
          (poly_ramifiedKernelHigh_succ q' F' R' S' N' G' d' f0' a' W' I' w' t')).eqTrans
          ((poly_modMul_add_right q' F' R' S' N' G' d' XI' _ _ hq hF hR hG).eqTrans
            (jet_add_congr q' F' N' (.eqRefl _) hterm)))).eqTrans ?_
      refine (jet_add_assoc q' F' N' _ _ _ pos).eqSymm.eqTrans ?_
      refine (jet_add_congr q' F' N' ih (.eqRefl _)).eqTrans ?_
      exact (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' w' (I' + t')).eqSymm.eqTrans
        (poly_towerEncode_congr q' F' R' S' N' G' d' f0' a' (.eqRefl W') (.eqRefl w') (add_succ I' t').eqSymm)
  have hlowI := (hlow_eq I).impE (le_refl I)
  have hXQ_eq : Γ ⊢[PRAAx] polyModMul q F R S N G d XI Q ≐ polyTowerEncode q F R S N G d f0 a W w D :=
    (poly_modMul_add_right q F R S N G d XI _ _ hq hF hR hG).eqTrans
      ((jet_add_congr q F N hlowI (.eqRefl _)).eqTrans
        ((hhigh_eq (monus D I)).eqTrans
          (poly_towerEncode_congr q F R S N G d f0 a (.eqRefl W) (.eqRefl w) (prti_add_monus I D hID))))
  have henc1 := poly_towerEncode_decode q F R S N f0 a z k U0 W C P1 D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have henc2 := poly_towerEncode_decode q F R S N f0 a z k U0 W C P2 D
    hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong
  have hsub_eq : Γ ⊢[PRAAx] polyModMul q F R S N G d XI Q ≐
      polySub q F N (polyMod q F R S N G d P1) (polyMod q F R S N G d P2) :=
    hXQ_eq.eqTrans ((poly_towerEncode_sub q F R S N G d f0 a W v1 v2 D D hq hF hR hG haN (le_refl D)).eqTrans
      (poly_sub_congr q F N henc1 henc2))
  have hmain : Γ ⊢[PRAAx] polyMod q F R S N G d P1 ≐
      jetAdd q F N (polyMod q F R S N G d P2) (polyModMul q F R S N G d XI Q) :=
    (poly_sub_add_cancel q F N (polyMod q F R S N G d P1) (polyMod q F R S N G d P2) pos
      (poly_mod_red q F R S N G d P1 hq hF hR hG)
      (poly_mod_red q F R S N G d P2 hq hF hR hG)).eqSymm.eqTrans
      ((jet_add_congr q F N hsub_eq.eqSymm (.eqRefl _)).eqTrans
        (jet_add_comm q F N (polyModMul q F R S N G d XI Q) (polyMod q F R S N G d P2)))
  exact .andI hQ_tr hmain

/-- Uniqueness / vanishing of the ramified kernel quotient when `P1 ≡ P2 (mod G, T^N)` and
`H_j = 0` for `j < I`. -/
theorem poly_ramified_kernel_zero [ModularCoefficients] [UnitalCoefficients]
    (q F R S N f0 a z k U0 V0 W C P1 P2 D I H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (_ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hID : Γ ⊢[PRAAx] le I D)
    (hmod_eq : Γ ⊢[PRAAx]
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) P1 ≐
      polyMod q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) P2)
    (hH0 : Γ ⊢[PRAAx] polyTowerVecZeroFm q F N I H) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    Γ ⊢[PRAAx] polyRamifiedKernelQuot q F R S N G d f0 a z U0 V0 W C P1 P2 D I H k ≐
      jetZero q F N := by
  intro G d
  have pos := le_trans Common.one_le_two hq
  have haD : Γ ⊢[PRAAx] le a d := prti_mul_le_self_left a D hD
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have haN : Γ ⊢[PRAAx] le a N := le_trans haD (le_trans (le_succ_self d) hdeg)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  let v1 := polyTowerDecode q F R S N G d f0 a z U0 W C P1 D k
  let v2 := polyTowerDecode q F R S N G d f0 a z U0 W C P2 D k
  let w := polyTowerVecSub q F N D v1 v2
  have hv_eq : Γ ⊢[PRAAx] v1 ≐ v2 :=
    (poly_towerDecode_mod_arg q F R S N G d f0 a z U0 W C P1 D k hq hF hR hG).eqSymm.eqTrans
      ((poly_towerDecode_congr q F R S N G d f0 a z D (.eqRefl U0) (.eqRefl W) (.eqRefl C)
        hmod_eq (.eqRefl k)).eqTrans
        (poly_towerDecode_mod_arg q F R S N G d f0 a z U0 W C P2 D k hq hF hR hG))
  have hv2_tr : Γ ⊢[PRAAx] polyTowerVecTruncFm q F N a D v2 :=
    (poly_towerDecode_digits_trunc q F R S N G d f0 a z U0 W C P2 D k
      hq hF hR hG hf0).andE₁
  have hlow0 (m : PTm n) : Γ ⊢[PRAAx] le m I ⟶
      polyRamifiedKernelLow q F R S N G d f0 a W V0 D I H m ≐ jetZero q F N := by
    ipra_induct m using [subst_polyRamifiedKernelLow, subst_jetZero]
    · ipra_enter [_h0] using [subst_polyRamifiedKernelLow, subst_jetZero]
      exact poly_ramifiedKernelLow_zero q F R S N G d f0 a W V0 D I H
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN, hH0] using
        [subst_polyRamifiedKernelLow, subst_jetZero]
      ipra_enter [hj] with [ih, pos, hq, hF, hR, hG, haN, hH0] using
        [subst_polyRamifiedKernelLow, subst_jetZero]
      ipra_scope j sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, V0, D, I, H]
      have hprev := ih.impE (le_trans (le_succ_self j) hj)
      have hj0 := poly_towerVecZero_of_fm q' F' N' I' H' j hH0 hj
      have hterm0 : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d' (polyModPow q' F' R' S' N' G' d' f0' (monus D' I' + j))
            (polyModMul q' F' R' S' N' G' d' V0' (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry H' j))) ≐
          jetZero q' F' N' :=
        (poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl _)
          ((poly_modMul_congr q' F' R' S' N' G' d' (.eqRefl V0')
            ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hj0).eqTrans
              (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a' hq hF hR hG haN))).eqTrans
            (poly_modMul_zero_right q' F' R' S' N' G' d' V0' hq hF hR hG))).eqTrans
          (poly_modMul_zero_right q' F' R' S' N' G' d' _ hq hF hR hG)
      exact (poly_ramifiedKernelLow_succ q' F' R' S' N' G' d' f0' a' W' V0' D' I' H' j).eqTrans
        ((jet_add_congr q' F' N' hprev hterm0).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))
  have hhigh0 (t : PTm n) : Γ ⊢[PRAAx] le t (monus D I) ⟶
      polyRamifiedKernelHigh q F R S N G d f0 a W I w t ≐ jetZero q F N := by
    dsimp only [w]
    ipra_induct t using [subst_polyRamifiedKernelHigh, subst_jetZero, subst_polyTowerVecSub]
    · ipra_enter [_h0] using [subst_polyRamifiedKernelHigh, subst_jetZero, subst_polyTowerVecSub]
      exact poly_ramifiedKernelHigh_zero q F R S N G d f0 a W I w
    · ipra_step [ih] with [pos, hq, hF, hR, hG, haN, hID, hv_eq, hv2_tr] using
        [subst_polyRamifiedKernelHigh, subst_jetZero, subst_polyTowerVecSub, subst_polyTowerVecTruncFm]
      ipra_enter [ht'] with [ih, pos, hq, hF, hR, hG, haN, hID, hv_eq, hv2_tr] using
        [subst_polyRamifiedKernelHigh, subst_jetZero, subst_polyTowerVecSub, subst_polyTowerVecTruncFm]
      ipra_scope t' sh Δ shifting [q, F, R, S, N, G, d, f0, a, W, I, v1, v2, D]
      let w' := polyTowerVecSub q' F' N' D' v1' v2'
      have hprev := ih.impE (le_trans (le_succ_self t') ht')
      have hltD : Δ ⊢[PRAAx] lt (I' + t') D' :=
        le_congr (add_succ I' t') (prti_add_monus I' D' hID) (add_le_add_left I' ht')
      have hv2_red : Δ ⊢[PRAAx] jetScale q' F' N' one (entry v2' (I' + t')) ≐
          entry v2' (I' + t') :=
        poly_red_of_trunc q' F' N' (entry v2' (I' + t')) a' pos
          (poly_towerVecTrunc_at q' F' N' a' D' v2' (I' + t') hv2_tr hltD)
      have hw_entry : Δ ⊢[PRAAx] entry w' (I' + t') ≐ jetZero q' F' N' :=
        (poly_towerVecSub_at q' F' N' D' v1' v2' (I' + t') hltD).eqTrans
          ((poly_sub_congr q' F' N' (entry_congr hv_eq (.eqRefl (I' + t')))
            (.eqRefl (entry v2' (I' + t')))).eqTrans
            (poly_sub_self q' F' N' (entry v2' (I' + t')) pos hv2_red))
      have hterm0 : Δ ⊢[PRAAx]
          polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry w' (I' + t')))
            (polyModPow q' F' R' S' N' G' d' f0' t') ≐ jetZero q' F' N' :=
        (poly_modMul_congr q' F' R' S' N' G' d'
          ((poly_towerEmbed_congr q' F' R' S' N' G' d' a' (.eqRefl W') hw_entry).eqTrans
            (poly_towerEmbed_zero q' F' R' S' N' G' d' W' a' hq hF hR hG haN))
          (.eqRefl _)).eqTrans
          (poly_modMul_zero_left q' F' R' S' N' G' d' _ hq hF hR hG)
      exact (poly_ramifiedKernelHigh_succ q' F' R' S' N' G' d' f0' a' W' I' w' t').eqTrans
        ((jet_add_congr q' F' N' hprev hterm0).eqTrans
          (poly_add_zero q' F' N' (jetZero q' F' N') pos (poly_zero_red q' F' N')))
  unfold polyRamifiedKernelQuot
  exact (jet_add_congr q F N ((hlow0 I).impE (le_refl I))
      ((hhigh0 (monus D I)).impE (le_refl (monus D I)))).eqTrans
    (poly_add_zero q F N (jetZero q F N) pos (poly_zero_red q F N))


/-- `jetMap` naturality of the ramified modulus `polyRamifiedMod`. -/
theorem jet_map_polyRamifiedMod [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 D z U0 : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x) :
    Γ ⊢[PRAAx] jetMap φ N x (polyRamifiedMod q₁ F₁ R₁ S₁ N f0 D z U0) ≐
      polyRamifiedMod q₂ F₂ R₂ S₂ N (jetMap φ N x f0) D (inst2 φ z x) (jetMap φ N x U0) := by
  unfold polyRamifiedMod
  exact (jet_map_polySub φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N
      (jetPower q₁ F₁ R₁ S₁ N f0 D) (jetAct q₁ F₁ R₁ S₁ N z U0)
      hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ).eqTrans
    (poly_sub_congr q₂ F₂ N
      (jet_map_power φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N f0 D hφ)
      (jet_map_jetAct φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N z U0 hφ))

/-- `jetMap` naturality of the base ring embedding `polyTowerEmbed`. -/
theorem jet_map_polyTowerEmbed [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d W a P : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d)
    (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] jetMap φ N x (polyTowerEmbed q₁ F₁ R₁ S₁ N G d W a P) ≐
      polyTowerEmbed q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x W) a (jetMap φ N x P) :=
  jet_map_polyCompMod φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d P W a hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG haN

/-- `jetMap` naturality of the `E[X]`-basis encoder `polyTowerEncode`. -/
theorem jet_map_polyTowerEncode [ModularCoefficients] [UnitalCoefficients]
    (φ : PTm 2) (q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N G d f0 a W c D m : PTm n)
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hF₁ : Γ ⊢[PRAAx] le one F₁) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw q₁ F₁))
    (hq₂ : Γ ⊢[PRAAx] le two q₂) (hF₂ : Γ ⊢[PRAAx] le one F₂) (hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q₂ F₂))
    (hφ : Γ ⊢[PRAAx] coeffHom φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x)
    (hG : Γ ⊢[PRAAx] polyMonic q₁ F₁ R₁ S₁ N G d)
    (haN : Γ ⊢[PRAAx] le a N) (hmD : Γ ⊢[PRAAx] le m D) :
    Γ ⊢[PRAAx] jetMap φ N x (polyTowerEncode q₁ F₁ R₁ S₁ N G d f0 a W c m) ≐
      polyTowerEncode q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x f0) a
        (jetMap φ N x W) (polyTowerVecMap φ N x D c) m := by
  have himp : Γ ⊢[PRAAx] le m D ⟶
      jetMap φ N x (polyTowerEncode q₁ F₁ R₁ S₁ N G d f0 a W c m) ≐
        polyTowerEncode q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x f0) a
          (jetMap φ N x W) (polyTowerVecMap φ N x D c) m := by
    ipra_induct m using [subst_jetMap, subst_polyTowerEncode, subst_polyTowerVecMap]
    · ipra_enter [_h0] with [hφ] using [subst_jetMap, subst_polyTowerEncode, subst_polyTowerVecMap]
      exact (jet_map_congr φ N x (poly_towerEncode_zero q₁ F₁ R₁ S₁ N G d f0 a W c)).eqTrans
        ((jet_map_zero φ q₁ F₁ R₁ S₁ q₂ F₂ R₂ S₂ x N hφ).eqTrans
          (poly_towerEncode_zero q₂ F₂ R₂ S₂ N (jetMap φ N x G) d (jetMap φ N x f0) a
            (jetMap φ N x W) (polyTowerVecMap φ N x D c)).eqSymm)
    · ipra_step [ih] with [hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG, haN] using
        [subst_jetMap, subst_polyTowerEncode, subst_polyTowerVecMap]
      ipra_enter [hm'] with [ih, hq₁, hF₁, hR₁, hq₂, hF₂, hR₂, hφ, hG, haN] using
        [subst_jetMap, subst_polyTowerEncode, subst_polyTowerVecMap]
      ipra_scope m' sh Δ shifting [q₁, F₁, R₁, S₁, q₂, F₂, R₂, S₂, x, N, G, d, f0, a, W, c, D]
      have hprev := ih.impE (le_trans (le_succ_self m') hm')
      refine (jet_map_congr φ N' x'
        (poly_towerEncode_succ q₁' F₁' R₁' S₁' N' G' d' f0' a' W' c' m')).eqTrans ?_
      refine (jet_map_add φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' _ _ hφ).eqTrans ?_
      refine (jet_add_congr q₂' F₂' N' hprev ?_).eqTrans
        (poly_towerEncode_succ q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' (jetMap φ N' x' f0') a'
          (jetMap φ N' x' W') (polyTowerVecMap φ N' x' D' c') m').eqSymm
      refine (jet_map_polyModMul φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' _ _
        hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG).eqTrans ?_
      exact poly_modMul_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d'
        ((jet_map_polyTowerEmbed φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' W' a' (entry c' m')
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG haN).eqTrans
          (poly_towerEmbed_congr q₂' F₂' R₂' S₂' N' (jetMap φ N' x' G') d' a'
            (.eqRefl (jetMap φ N' x' W')) (poly_towerVecMap_at φ N' x' D' c' m' hm').eqSymm))
        (jet_map_polyModPow φ q₁' F₁' R₁' S₁' q₂' F₂' R₂' S₂' x' N' G' d' f0' m'
          hq₁ hF₁ hR₁ hq₂ hF₂ hR₂ hφ hG)
  exact himp.impE hmD

/-- Evaluating the fundamental ramification identity at any scalar root `r` of `G`:
`f0(r)^D = z · U0(r)` in `R`. -/
theorem poly_eval_ramified_param_pow_top [ModularCoefficients] [UnitalCoefficients]
    (q F R S r N f0 a D z U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + one) N)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S r N (polyRamifiedMod q F R S N f0 D z U0) ≐
      coeffZero q F) :
    Γ ⊢[PRAAx] coeffPower q F R S (towerEval q F R S r N f0) D ≐
      coeffMul q F R S z (towerEval q F R S r N U0) := by
  have pos := le_trans Common.one_le_two hq
  let G := polyRamifiedMod q F R S N f0 D z U0
  let d := a * D
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prti_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prti_le_two_mul_of_add_one d one N hN
  have hdeg : Γ ⊢[PRAAx] lt d N := prti_lt_of_two_mul_add_one d N hN
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hf0_red : Γ ⊢[PRAAx] jetScale q F N one f0 ≐ f0 :=
    poly_red_of_trunc q F N f0 (succ a) pos hf0.andE₂.andE₁
  refine (poly_eval_modPow_of_root q F R S r N G d f0 D hq hF hR hG hd h2d hf0_red hroot).eqSymm.eqTrans ?_
  refine (tower_eval_congr q F R S (.eqRefl r) (.eqRefl N)
    (poly_ramified_param_pow_top q F R S N f0 a D z U0 hq hF hR hf0 ha hD hU0 hN)).eqTrans ?_
  exact poly_eval_act q F R S r N z U0 hq hF hR

private def polyTowerEvalSumData (q F R S w a y c : PTm n) : PTm n :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT w a) (pairT y c))
omit [Coefficients] in
ipra_subst polyTowerEvalSumData

private def polyTowerEvalSumStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  coeffZero (fstT qF) (sndT qF)

private def polyTowerEvalSumStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let wa := fstT (sndT (var 2))
  let yc := sndT (sndT (var 2))
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let w := fstT wa
  let a := sndT wa
  let y := fstT yc
  let c := sndT yc
  coeffAdd q F (var 1)
    (coeffMul q F R S (towerEval q F R S w a (entry c (var 0))) (coeffPower q F R S y (var 0)))

/-- Scalar evaluation sum `∑_{j < m} c_j(w) · y^j` in `R`. -/
def polyTowerEvalSum (q F R S w a y c m : PTm n) : PTm n :=
  ap2 (rec2 polyTowerEvalSumStart polyTowerEvalSumStep) m
    (polyTowerEvalSumData q F R S w a y c)
omit [Coefficients] in
ipra_subst polyTowerEvalSum [subst_ap2, subst_polyTowerEvalSumData]

theorem poly_towerEvalSum_congr (q F R S a : PTm n) {w w' y y' c c' m m' : PTm n}
    (hw : Γ ⊢[PRAAx] w ≐ w') (hy : Γ ⊢[PRAAx] y ≐ y')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] polyTowerEvalSum q F R S w a y c m ≐ polyTowerEvalSum q F R S w' a y' c' m' := by
  unfold polyTowerEvalSum polyTowerEvalSumData
  exact congrAp2 _ hm (Common.congrPairT (.eqRefl _)
    (Common.congrPairT (Common.congrPairT hw (.eqRefl a)) (Common.congrPairT hy hc)))

theorem poly_towerEvalSum_zero (q F R S w a y c : PTm n) :
    Γ ⊢[PRAAx] polyTowerEvalSum q F R S w a y c zero ≐ coeffZero q F := by
  refine (rec2_zero polyTowerEvalSumStart polyTowerEvalSumStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 polyTowerEvalSumStart (polyTowerEvalSumData q F R S w a y c) ≐ _
  ipra_eval [inst1, polyTowerEvalSumStart, polyTowerEvalSumData, subst_coeffZero]

theorem poly_towerEvalSum_succ (q F R S w a y c m : PTm n) :
    Γ ⊢[PRAAx] polyTowerEvalSum q F R S w a y c (succ m) ≐
      coeffAdd q F (polyTowerEvalSum q F R S w a y c m)
        (coeffMul q F R S (towerEval q F R S w a (entry c m)) (coeffPower q F R S y m)) := by
  refine (rec2_succ polyTowerEvalSumStart polyTowerEvalSumStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 polyTowerEvalSumStep m (polyTowerEvalSum q F R S w a y c m)
    (polyTowerEvalSumData q F R S w a y c) ≐ _
  ipra_eval [polyTowerEvalSumStep, polyTowerEvalSumData, subst_coeffAdd, subst_coeffMul,
    subst_towerEval, subst_entry, subst_coeffPower]

/-- Scalar root-evaluation transport for `polyTowerEncode`:
evaluating `Φ(c, m)` at any root `r` of `G` yields `∑_{j < m} c_j(W(r)) · f0(r)^j`. -/
theorem poly_eval_towerEncode_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S r N G d f0 a W c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q F R S N G d)
    (hd : Γ ⊢[PRAAx] le one d) (h2d : Γ ⊢[PRAAx] le (two * d) N)
    (hW : Γ ⊢[PRAAx] jetScale q F N one W ≐ W)
    (hf0 : Γ ⊢[PRAAx] jetScale q F N one f0 ≐ f0)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S r N G ≐ coeffZero q F) :
    Γ ⊢[PRAAx] towerEval q F R S r N (polyTowerEncode q F R S N G d f0 a W c m) ≐
      polyTowerEvalSum q F R S (towerEval q F R S r N W) a (towerEval q F R S r N f0) c m := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct m using [subst_towerEval, subst_polyTowerEncode, subst_polyTowerEvalSum]
  · exact (tower_eval_congr q F R S (.eqRefl r) (.eqRefl N)
      (poly_towerEncode_zero q F R S N G d f0 a W c)).eqTrans
      ((poly_eval_zero q F R S r N hq hF hR).eqTrans
        (poly_towerEvalSum_zero q F R S (towerEval q F R S r N W) a (towerEval q F R S r N f0) c).eqSymm)
  · ipra_step [ih] with [pos, hq, hF, hR, hG, hd, h2d, hW, hf0, hroot] using
      [subst_towerEval, subst_polyTowerEncode, subst_polyTowerEvalSum]
    ipra_scope m' sh Δ shifting [q, F, R, S, r, N, G, d, f0, a, W, c]
    have hterm : Δ ⊢[PRAAx]
        towerEval q' F' R' S' r' N'
          (polyModMul q' F' R' S' N' G' d'
            (polyTowerEmbed q' F' R' S' N' G' d' W' a' (entry c' m'))
            (polyModPow q' F' R' S' N' G' d' f0' m')) ≐
        coeffMul q' F' R' S'
          (towerEval q' F' R' S' (towerEval q' F' R' S' r' N' W') a' (entry c' m'))
          (coeffPower q' F' R' S' (towerEval q' F' R' S' r' N' f0') m') :=
      (poly_eval_modMul_of_root q' F' R' S' r' N' G' d' _ _ hq hF hR hG h2d
        (poly_compMod_red q' F' R' S' N' G' d' (entry c' m') W' a' hq hF hR hG)
        (poly_red_of_trunc q' F' N' _ d' pos (poly_modPow_trunc q' F' R' S' N' G' d' f0' m' hq hF hR hG)) hroot).eqTrans
        (mul_pair_congr q' F' R' S'
          (poly_eval_compMod_of_root q' F' R' S' r' N' G' d' (entry c' m') W' a'
            hq hF hR hG hd h2d hW hroot)
          (poly_eval_modPow_of_root q' F' R' S' r' N' G' d' f0' m'
            hq hF hR hG hd h2d hf0 hroot))
    refine (tower_eval_congr q' F' R' S' (.eqRefl r') (.eqRefl N')
      (poly_towerEncode_succ q' F' R' S' N' G' d' f0' a' W' c' m')).eqTrans ?_
    refine (tower_eval_add q' F' R' S' r' N' _ _ pos).eqTrans ?_
    exact (sum_congr q' F' ih hterm).eqTrans
      (poly_towerEvalSum_succ q' F' R' S' (towerEval q' F' R' S' r' N' W') a'
        (towerEval q' F' R' S' r' N' f0') c' m').eqSymm

/-- Full root-evaluation transport of the Nakayama decomposition:
any reduced polynomial `P` evaluates at a root `r` of `G = f0^D - z · U0`
to `∑_{j < D} Ψ(P)_j(W(r)) · f0(r)^j`. -/
theorem poly_eval_ramified_decomp_of_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S r N f0 a z k U0 W C P D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hf0 : Γ ⊢[PRAAx] polyMonic q F R S N f0 a)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (hU0 : Γ ⊢[PRAAx] polyTrunc q F N U0 (a * D) ≐ U0)
    (hN : Γ ⊢[PRAAx] le (two * (a * D) + succ a) N)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F)
    (hW : Γ ⊢[PRAAx] polyTrunc q F N W (a * D) ≐ W)
    (hC : Γ ⊢[PRAAx] polyTrunc q F N C (a * D) ≐ C)
    (hW_cong : Γ ⊢[PRAAx] W ≐ jetAdd q F N
      (polyRamifiedIndet q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D))
      (polyModMul q F R S N (polyRamifiedMod q F R S N f0 D z U0) (a * D) f0 C))
    (hP : Γ ⊢[PRAAx] jetScale q F N one P ≐ P)
    (hroot : Γ ⊢[PRAAx] towerEval q F R S r N (polyRamifiedMod q F R S N f0 D z U0) ≐
      coeffZero q F) :
    let G := polyRamifiedMod q F R S N f0 D z U0
    let d := a * D
    let w := towerEval q F R S r N W
    let y := towerEval q F R S r N f0
    Γ ⊢[PRAAx] towerEval q F R S r N P ≐
      polyTowerEvalSum q F R S w a y (polyTowerDecode q F R S N G d f0 a z U0 W C P D k) D := by
  intro G d w y
  have pos := le_trans Common.one_le_two hq
  have hd : Γ ⊢[PRAAx] le one d := le_trans ha (prti_mul_le_self_left a D hD)
  have h2d : Γ ⊢[PRAAx] le (two * d) N := prti_le_two_mul_of_add_one d (succ a) N hN
  have hdeg : Γ ⊢[PRAAx] lt d N :=
    prti_lt_of_two_mul_add_one d N (prti_le_two_mul_one_of_succ d a N hN)
  have hG : Γ ⊢[PRAAx] polyMonic q F R S N G d :=
    poly_ramifiedMod_monic q F R S N f0 a D z U0 hq hF hR hf0 hD hdeg hU0
  have hW_red : Γ ⊢[PRAAx] jetScale q F N one W ≐ W :=
    poly_red_of_trunc q F N W d pos hW
  have hf0_red : Γ ⊢[PRAAx] jetScale q F N one f0 ≐ f0 :=
    poly_red_of_trunc q F N f0 (succ a) pos hf0.andE₂.andE₁
  refine (poly_eval_mod_of_root q F R S r N G d P hq hF hR hG hP hroot).eqSymm.eqTrans ?_
  refine (tower_eval_congr q F R S (.eqRefl r) (.eqRefl N)
    (poly_towerEncode_decode q F R S N f0 a z k U0 W C P D
      hq hF hR hf0 ha hD hU0 hN hz hW hC hW_cong).eqSymm).eqTrans ?_
  exact poly_eval_towerEncode_of_root q F R S r N G d f0 a W
    (polyTowerDecode q F R S N G d f0 a z U0 W C P D k) D
    hq hF hR hG hd h2d hW_red hf0_red hroot

end LeanProofs.IPRA.Algebra.FiniteSeries
