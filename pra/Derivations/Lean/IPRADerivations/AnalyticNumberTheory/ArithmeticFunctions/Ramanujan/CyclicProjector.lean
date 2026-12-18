import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedDivisors
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Norm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Invariance
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiUpper
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitLift
import IPRADerivations.Foundations.SignedSumLemmas

/-! # The Ramanujan cyclic idempotent projector, Hölder's formula, and unit-invariant scalar readout

For any modulus `P ≥ 1`, the scaled cyclic projector `P · E` in `ℚ[ℤ/Pℤ]` has coordinates
`C_P(a) = Ramanujan.signed P a`. Without factoring `P` into primes or assuming `P` squarefree,
we derive in `Prf PRAAx`:

* `signed_mod`, `signed_modSub_zero`, `signed_one`: modular periodicity, conjugation symmetry,
  and `C_M(1) = μ(M)`;
* `sum_multiples_divisor`: for `P ≐ g₀ * q₀ ≐ G * L`,
  `∑_{v < P} [L ∣ v] · C_{q₀}(v) = G · φ(q₀) · [q₀ ∣ L]`;
* `shifted_multiple_conv`: for `P ≐ d₁ * F₁` and `q₀ = P / gcd(P, c)`,
  `φ(q₀) · F₁ · ∑_{u < P} [F₁ ∣ u] · C_P(modSub P c u) = P · ∑_{v < P} [d₁ ∣ v] · [gcd(v, P) = 1] · C_{q₀}(v)`;
* `subgroup_annihilate`: for `P ≐ d * F` with `d ≥ 2`,
  `∑_{u < P} [F ∣ u] · C_P(modSub P c u) = 0`;
* `holder_formula`: with `q₀ = P / gcd(P, c)`, `φ(q₀) · C_P(c) = φ(P) · C_{q₀}(1)`;
* `projector_idempotent`: `((P E) * (P E))(c) = P · C_P(c)`;
* `gcd_fiber_conv`: for `P ≐ g * M`, `∑_{u < P, gcd(u, P) = g} C_P(modSub P c u) = C_M(1) · C_P(c)`;
* `unit_invariant_mobius_readout` and `unit_invariant_readout`: for any unit-invariant signed
  vector `Y` modulo `P`, `φ(P) · ((P E) * Y)(c) = ((P E) * Y)(0) · C_P(c)`. -/

set_option autoImplicit false
set_option maxHeartbeats 960000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open CoprimeMask (coefficient subst_coefficient positiveMobius negativeMobius divisorBody divisor_at)
open ComplementaryDivisors (count both both_at duality multiple_mask gcd_mask)
open ShiftedDivisors (modSub subst_modSub modSub_lt rem_idem dvd_modSub_zero_iff shiftedCount shiftedBoth_at shifted_duality)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUnitLift (liftUnit lift_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul gauss coprime_dvd_left gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.Foundations.NaturalGram (terms terms_at dot subst_dot col_at row_at against sum_columns column_dot)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_quo {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem subst_rem {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_phi {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (phi a) = phi (Syn.subst σ a) := by
  simp [phi, subst_ap2]

/-! ## Modular reduction, conjugation symmetry, and `C_M(1) = μ(M)` -/

private theorem divides_of_coeff (side : Bool) {P d : PTm n}
    (h : Γ ⊢[PRAAx] neg (coefficient (mobius side) P d ≐ zero)) :
    Γ ⊢[PRAAx] P ≐ d * quo P d := by
  ipra_cases (zero_or_succ d) as [z, pos] with [h]
  · exact .botE _ (h.impE (coefficient_zero_index _ _ _ z))
  ipra_cases (eq_or_ne (rem P d) zero) as [yes, no] with [h, pos]
  · exact eq_of_dvd' pos yes
  exact .botE _ (h.impE (coefficient_nondivisor _ _ _ no))

theorem part_mod (side : Bool) {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (c : PTm n) :
    Γ ⊢[PRAAx] part side P (rem c P) ≐ part side P c := by
  have hp_pos := Common.pos_of_one_le hp
  unfold part
  apply sum_congr_bounded
  ipra_enter [_hd] with [hp_pos] using [subst_rem]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  refine (part_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (part_at _ _ _ _).eqSymm)
  unfold contribution
  ipra_cases (eq_or_ne (coefficient (mobius side) (S P) (var 0)) zero)
    as [z, nz] with [hp_pos]
  · exact (mul_eq_zero_of_left z).eqTrans (mul_eq_zero_of_left z).eqSymm
  · have eP := divides_of_coeff side nz
    have hF := pos_of_eq_mul hp_pos eP
    have hrem := Division.rem_rem_of_mul (x := S c) hF hp_pos (eP.eqTrans (mul_comm _ _))
    exact congrMul (.eqRefl _) (congrMul (.eqRefl _) (Common.congrEqb hrem (.eqRefl zero)))

theorem signed_mod {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (signed P (rem c P)) (signed P c) :=
  ZT.eq_of_parts (part_mod true hp c) (part_mod false hp c)

theorem part_modSub_zero (side : Bool) {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (u : PTm n) :
    Γ ⊢[PRAAx] part side P (modSub P zero u) ≐ part side P u := by
  have hp_pos := Common.pos_of_one_le hp
  unfold part
  apply sum_congr_bounded
  ipra_enter [_hd] with [hp_pos] using [subst_modSub]
  refine (part_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (part_at _ _ _ _).eqSymm)
  unfold contribution
  ipra_cases (eq_or_ne (coefficient (mobius side) (Syn.subst (fun i => var i.succ) P) (var 0)) zero)
    as [z, nz] with [hp_pos]
  · ipra_rw! [z]
  · have eP := divides_of_coeff side nz
    exact congrMul (.eqRefl _) (congrMul (.eqRefl _)
      (dvd_modSub_zero_iff hp_pos (eP.eqTrans (mul_comm _ _)) _))

theorem signed_modSub_zero {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (signed P (modSub P zero u)) (signed P u) :=
  ZT.eq_of_parts (part_modSub_zero true hp u) (part_modSub_zero false hp u)

/-- The Möbius value `μ(M)` as a signed integer `⟨μ⁺(M+1, M), μ⁻(M+1, M)⟩`. -/
def mobiusZ (M : PTm n) : ZT n := ⟨muP (succ M) M, muN (succ M) M⟩

theorem signed_one {M : PTm n} (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] ZT.eq (signed M one) (mobiusZ M) := by
  have hm_pos := Common.pos_of_one_le hm
  let b : ZB := ⟨partBody true, partBody false⟩
  have hsum : signed M one = b.sum (succ M) (pairT M one) := rfl
  apply ZT.derive
  rw [hsum, ZB.toZ_sum_point b (j := M) (Order.lt_succ_of_le (le_refl M))]
  · apply ZT.toZ_eq
    have hsg : Γ ⊢[PRAAx] sg M ≐ one := (Common.congrSg hm_pos).eqTrans (sg_succ _)
    have hremM : Γ ⊢[PRAAx] eqb (rem M M) zero ≐ one := eqb_of_eq (dvd_self' hm_pos)
    have hquoM : Γ ⊢[PRAAx] quo M M ≐ one :=
      Totient.quo_eq hm_pos (q := one) (r := zero)
        ((add_zero (M * one)).eqTrans (Common.mul_one_right M)).eqSymm
        (Order.zero_lt_of_eq_succ hm_pos)
    have hrem1 : Γ ⊢[PRAAx] eqb (rem one (quo M M)) zero ≐ one :=
      eqb_of_eq ((congrAp2 remF (.eqRefl one) hquoM).eqTrans (Euler.rem_one one))
    unfold mobiusZ
    refine ZT.eq_of_parts ?_ ?_
    · refine (part_at true M one M).eqTrans ?_
      unfold contribution coefficient amount
      have hmu : inst2 (mobius true) M (succ M) = muP (succ M) M := by
        simp [mobius, positiveMobius, inst2]
      rw [hmu]
      exact (congrMul (congrMul (congrMul hsg hremM) (.eqRefl _)) (congrMul hquoM hrem1)).eqTrans
        (by ipra_ring)
    · refine (part_at false M one M).eqTrans ?_
      unfold contribution coefficient amount
      have hmu : inst2 (mobius false) M (succ M) = muN (succ M) M := by
        simp [mobius, negativeMobius, inst2]
      rw [hmu]
      exact (congrMul (congrMul (congrMul hsg hremM) (.eqRefl _)) (congrMul hquoM hrem1)).eqTrans
        (by ipra_ring)
  · ipra_enter [_hd, hne] with [hm_pos] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let d : PTm (n + 1) := var 0
    let Δ := LeanProofs.IPRA.neg (d ≐ S M) :: lt d (S M).succ :: Γ.map Fm.shift
    have vanish : ∀ side : Bool, Δ ⊢[PRAAx] inst2 (partBody side) d (pairT (S M) one) ≐ zero := by
      intro side
      refine (part_at side (S M) one d).eqTrans ?_
      unfold contribution
      ipra_cases (zero_or_succ d) as [zd, posd] with [hm_pos, hne]
      · exact mul_eq_zero_of_left (coefficient_zero_index side (S M) d zd)
      · ipra_cases (eq_or_ne (rem (S M) d) zero) as [dvdM, ndvdM] with [hm_pos, hne, posd]
        · let Δ_dvd := (rem (S M) d ≐ zero) :: (d ≐ (pred d).succ) :: Δ
          have eM := eq_of_dvd' posd dvdM
          have hF := pos_of_eq_mul hm_pos eM
          have hFne1 : Δ_dvd ⊢[PRAAx] neg (quo (S M) d ≐ one) := by
            refine .impI ?_
            have edM := (eM.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (Common.mul_one_right d))).eqSymm
            exact hne.wk.impE edM
          have hF2 := AnalyticNumberTheory.CoprimeModulus.two_le_of_ne (Common.one_le_of_pos hF) hFne1
          have hrem1 : Δ_dvd ⊢[PRAAx] rem one (quo (S M) d) ≐ one :=
            (Division.div_mod_of_lt hF hF2).andE₂
          have hne0 : Δ_dvd ⊢[PRAAx] neg (rem one (quo (S M) d) ≐ zero) :=
            .impI (succ_ne_zero (hrem1.wk.eqSymm.eqTrans Prf.hyp0))
          exact mul_eq_zero_of_right (mul_eq_zero_of_right (eqb_of_ne hne0))
        · exact mul_eq_zero_of_left (coefficient_nondivisor side (S M) d ndvdM)
    exact ZT.eq_of_parts (vanish true) (vanish false)

/-! ## Signed dot products and cyclic convolution -/

/-- Natural body `(u, ⟨⟨P, c⟩, y⟩) ↦ b(modSub P c u, y)`. -/
def shiftRevB (b : PTm 2) : PTm 2 :=
  Syn.subst ![modSub (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0), sndT (var 1)] b

theorem shiftRevB_at (b : PTm 2) (P c y u : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftRevB b) u (pairT (pairT P c) y) ≐ inst2 b (modSub P c u) y := by
  let z := pairT (pairT P c) y
  have eq_b : inst2 (shiftRevB b) u z =
      inst2 b (modSub (fstT (fstT z)) (sndT (fstT z)) u) (sndT z) := by
    simp only [shiftRevB, inst2, Syn.subst_subst]
    congr 1; funext j; fin_cases j <;> simp [subst_modSub]
  rw [eq_b]
  have hP : Γ ⊢[PRAAx] fstT (fstT z) ≐ P := (congrFst (fst_pair (pairT P c) y)).eqTrans (fst_pair P c)
  have hc : Γ ⊢[PRAAx] sndT (fstT z) ≐ c := (congrSnd (fst_pair (pairT P c) y)).eqTrans (snd_pair P c)
  have hy : Γ ⊢[PRAAx] sndT z ≐ y := snd_pair (pairT P c) y
  exact congrInst2 b (congrAp2 remF (congrAdd hc (congrMonus hP (congrAp2 remF (.eqRefl u) hP))) hP) hy

/-- Signed body `(u, ⟨⟨P, c⟩, y⟩) ↦ g(modSub P c u, y)`. -/
def shiftRevZB (g : ZB) : ZB := ⟨shiftRevB g.pos, shiftRevB g.neg⟩

theorem shiftRevZB_val (g : ZB) (P c y u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((shiftRevZB g).val u (pairT (pairT P c) y)) (g.val (modSub P c u) y) :=
  ZT.eq_of_parts (shiftRevB_at g.pos P c y u) (shiftRevB_at g.neg P c y u)

/-- Signed pointwise product `(u, ⟨x, z⟩) ↦ f(u, x) · g(u, z)`. -/
def signedDot (f g : ZB) : ZB :=
  ⟨addBody (terms f.pos g.pos) (terms f.neg g.neg),
   addBody (terms f.pos g.neg) (terms f.neg g.pos)⟩

theorem signedDot_val (f g : ZB) (u x z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((signedDot f g).val u (pairT x z)) (f.val u x * g.val u z) := by
  refine ZT.eq_of_parts ?_ ?_
  · change Γ ⊢[PRAAx] inst2 (addBody (terms f.pos g.pos) (terms f.neg g.neg)) u (pairT x z) ≐
      inst2 f.pos u x * inst2 g.pos u z + inst2 f.neg u x * inst2 g.neg u z
    rw [inst2_addBody]
    exact congrAdd (terms_at f.pos g.pos u x z) (terms_at f.neg g.neg u x z)
  · change Γ ⊢[PRAAx] inst2 (addBody (terms f.pos g.neg) (terms f.neg g.pos)) u (pairT x z) ≐
      inst2 f.pos u x * inst2 g.neg u z + inst2 f.neg u x * inst2 g.pos u z
    rw [inst2_addBody]
    exact congrAdd (terms_at f.pos g.neg u x z) (terms_at f.neg g.pos u x z)

theorem toZ_signedDot_ofNat (m : PTm 2) (g : ZB) (N x z : PTm n) :
    ZT.toZ Γ ((signedDot (ZB.ofNat m) g).sum N (pairT x z)) =
      Groth.ι (Q.mk Γ (dot m g.pos N x z)) - Groth.ι (Q.mk Γ (dot m g.neg N x z)) := by
  have zdot : ∀ b : PTm 2, Γ ⊢[PRAAx] dot (zero : PTm 2) b N x z ≐ zero := by
    intro b
    unfold dot
    refine Prf.eqTrans ?_ (sum_zeroB (Γ := Γ) N zero)
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hu]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    have z1 : inst2 (zero : PTm 2) u (S x) = zero := by simp [inst2]
    have z2 : inst2 (zero : PTm 2) u zero = zero := by simp [inst2]
    rw [z2]
    exact (terms_at (zero : PTm 2) b u (S x) (S z)).eqTrans (by rw [z1]; exact zero_mul _)
  have hp := natEq ((sum_add (Γ := Γ) (terms m g.pos) (terms zero g.neg) N (pairT x z)).eqTrans
    ((congrAdd (.eqRefl _) (zdot g.neg)).eqTrans (add_zero _)))
  have hn := natEq ((sum_add (Γ := Γ) (terms m g.neg) (terms zero g.pos) N (pairT x z)).eqTrans
    ((congrAdd (.eqRefl _) (zdot g.pos)).eqTrans (add_zero _)))
  rw [ZB.toZ_sum]
  dsimp only [signedDot, ZB.ofNat, dot] at hp hn ⊢
  linear_combination hp - hn

/-- Cyclic convolution `∑_{u < P} f(u, x) · g(modSub P c u, y)`. -/
def cyclicConv (f g : ZB) (P c x y : PTm n) : ZT n :=
  (signedDot f (shiftRevZB g)).sum P (pairT x (pairT (pairT P c) y))

theorem cyclicConv_term (f g : ZB) (P c x y u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((signedDot f (shiftRevZB g)).val u (pairT x (pairT (pairT P c) y)))
      (f.val u x * g.val (modSub P c u) y) := by
  apply ZT.derive
  rw [ZT.toZ_eq (signedDot_val f (shiftRevZB g) u x (pairT (pairT P c) y)),
    ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (shiftRevZB_val g P c y u)]

/-- Multiple indicator `(u, F) ↦ [F ∣ u]`. -/
def mulMask : PTm 2 := eqb (rem (var 0) (var 1)) zero

theorem mulMask_at (u F : PTm n) : inst2 mulMask u F = eqb (rem u F) zero := by
  simp [mulMask, inst2]

/-! ## Step 1: Master multiple-mask identity `∑_{v < P} [L ∣ v] · C_{q₀}(v) = G · φ(q₀) · [q₀ ∣ L]` -/

/-- `(u, ⟨⟨g₀, G⟩, k⟩) ↦ [G ∣ g₀ · u] · [k ∣ u]`. -/
private def scaledPairMask : PTm 2 :=
  eqb (rem (fstT (fstT (var 1)) * var 0) (sndT (fstT (var 1)))) zero *
    eqb (rem (var 0) (sndT (var 1))) zero

private theorem scaledPairMask_at (u g₀ G k : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledPairMask u (pairT (pairT g₀ G) k) ≐
      eqb (rem (g₀ * u) G) zero * eqb (rem u k) zero := by
  ipra_eval [scaledPairMask, subst_rem]

private theorem count_scaled_reindex {P g₀ q₀ G k : PTm n}
    (hg₀ : Γ ⊢[PRAAx] g₀ ≐ succ (pred g₀)) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (eq₀ : Γ ⊢[PRAAx] P ≐ g₀ * q₀) :
    Γ ⊢[PRAAx] count P G (g₀ * k) ≐ ap2 (sumF scaledPairMask) q₀ (pairT (pairT g₀ G) k) := by
  let z := pairT (pairT g₀ G) k
  let liftBoth : PTm 3 := Syn.subst ![var 0, var 2] both
  have h0 : Γ ⊢[PRAAx] count P G (g₀ * k) ≐ ap3 (sum2F liftBoth) P zero (pairT G (g₀ * k)) :=
    (sum2_eq_sum_ignore_parameter both P zero (pairT G (g₀ * k))).eqSymm
  have h1 : Γ ⊢[PRAAx] ap3 (sum2F liftBoth) P zero (pairT G (g₀ * k)) ≐
      ap3 (sum2F (GcdFiber.rB scaledPairMask)) P g₀ z := by
    refine sum2_congr_bounded liftBoth (GcdFiber.rB scaledPairMask) zero (pairT G (g₀ * k)) g₀ z P ?_
    ipra_enter [_hw] with [hg₀, hk] using [z]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let w : PTm (n + 1) := var 0
    let Δ := lt w (S P) :: Γ.map Fm.shift
    rw [inst3_ignore_parameter, GcdFiber.inst3_rB]
    refine (both_at w (S G) (S g₀ * S k)).eqTrans (Prf.eqTrans ?_
      (congrMul (.eqRefl _) (scaledPairMask_at (quo w (S g₀)) (S g₀) (S G) (S k))).eqSymm)
    ipra_cases (eq_or_ne (rem w (S g₀)) zero) as [hdw, hndw] with [hg₀, hk]
    · have ew := eq_of_dvd' hg₀ hdw
      have hiff : ((rem w (S g₀) ≐ zero) :: Δ) ⊢[PRAAx]
          eqb (rem (quo w (S g₀)) (S k)) zero ≐ eqb (rem w (S g₀ * S k)) zero :=
        GcdFiber.eqb_iff
          (.impI (dvd_congr ew.wk.eqSymm (GcdFiber.dvd_mul_both hg₀.wk hk.wk Prf.hyp0)))
          (.impI (GcdFiber.dvd_cancel hg₀.wk hk.wk (dvd_congr ew.wk Prf.hyp0)))
      exact (congrMul (Common.congrEqb (congrAp2 remF ew (.eqRefl _)) (.eqRefl zero)) hiff.eqSymm).eqTrans
        ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq hdw).eqSymm (.eqRefl _)))
    · have hnd_prod : (neg (rem w (S g₀) ≐ zero) :: Δ) ⊢[PRAAx] neg (rem w (S g₀ * S k) ≐ zero) := by
        refine .impI ?_
        have dg0 : ((rem w (S g₀ * S k) ≐ zero) :: neg (rem w (S g₀) ≐ zero) :: Δ) ⊢[PRAAx]
            dvd (S g₀) (S g₀ * S k) := dvd_of_eq' hg₀.wk (w := S k) (.eqRefl _)
        exact hndw.wk.impE (dvd_trans' hg₀.wk (pos_mul hg₀.wk hk.wk) dg0 Prf.hyp0)
      exact (mul_eq_zero_of_right (eqb_of_ne hnd_prod)).eqTrans
        (mul_eq_zero_of_left (eqb_of_ne hndw)).eqSymm
  have hceil : Γ ⊢[PRAAx] quo (P + pred g₀) g₀ ≐ q₀ :=
    (congrAp2 quoF (congrAdd eq₀ (.eqRefl (pred g₀))) (.eqRefl g₀)).eqTrans
      (GcdFiber.quo_mul_ceil hg₀ q₀)
  exact h0.eqTrans (h1.eqTrans ((GcdFiber.reindex scaledPairMask hg₀).eqTrans
    (congrAp2 (sumF scaledPairMask) hceil (.eqRefl z))))

/-- `(u, k, ⟨⟨g₀, G⟩, q₀⟩) ↦ coefficient (mobius side) q₀ k * ([G ∣ g₀ · u] · [k ∣ u])`. -/
private def step1Matrix (side : Bool) : PTm 3 :=
  coefficient (mobius side) (sndT (var 2)) (var 1) *
    (eqb (rem (fstT (fstT (var 2)) * var 0) (sndT (fstT (var 2)))) zero *
      eqb (rem (var 0) (var 1)) zero)

private theorem step1Matrix_at (side : Bool) (u k g₀ G q₀ : PTm n) :
    Γ ⊢[PRAAx] inst3 (step1Matrix side) u k (pairT (pairT g₀ G) q₀) ≐
      coefficient (mobius side) q₀ k * (eqb (rem (g₀ * u) G) zero * eqb (rem u k) zero) := by
  let z := pairT (pairT g₀ G) q₀
  change Γ ⊢[PRAAx] Syn.subst ![u, k, z] (step1Matrix side) ≐ _
  simp only [step1Matrix, PTm.subst_mul, subst_coefficient, subst_eqb, subst_rem,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, PTm.subst_zero]
  have hg₀ : Γ ⊢[PRAAx] fstT (fstT z) ≐ g₀ := (congrFst (fst_pair (pairT g₀ G) q₀)).eqTrans (fst_pair g₀ G)
  have hG : Γ ⊢[PRAAx] sndT (fstT z) ≐ G := (congrSnd (fst_pair (pairT g₀ G) q₀)).eqTrans (snd_pair g₀ G)
  have hq₀ : Γ ⊢[PRAAx] sndT z ≐ q₀ := snd_pair (pairT g₀ G) q₀
  have hc : Γ ⊢[PRAAx] coefficient (mobius side) (sndT z) k ≐ coefficient (mobius side) q₀ k := by
    unfold coefficient
    have hinst : Γ ⊢[PRAAx] inst2 (mobius side) k (succ (sndT z)) ≐ inst2 (mobius side) k (succ q₀) :=
      congrInst2 (mobius side) (.eqRefl k) (congrSucc hq₀)
    exact congrMul (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF hq₀ (.eqRefl k)) (.eqRefl zero))) hinst
  exact congrMul hc (congrMul
    (Common.congrEqb (congrAp2 remF (congrMul hg₀ (.eqRefl u)) hG) (.eqRefl zero)) (.eqRefl _))

private theorem dot_mulMask_part (side : Bool) {P g₀ q₀ G L : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (eq₀ : Γ ⊢[PRAAx] P ≐ g₀ * q₀) (eL : Γ ⊢[PRAAx] P ≐ G * L) :
    Γ ⊢[PRAAx] dot mulMask (part side (var 1) (var 0)) P L q₀ ≐
      G * ap2 (sumF (oB (step1Matrix side))) q₀ (pairT (succ q₀) (pairT (pairT g₀ G) q₀)) := by
  have hg₀ := pos_of_eq_mul hp (eq₀.eqTrans (mul_comm _ _))
  have hq₀ := pos_of_eq_mul hp eq₀
  have hL := pos_of_eq_mul hp eL
  let z3 := pairT (pairT g₀ G) q₀
  have h_dual : Γ ⊢[PRAAx] dot mulMask (part side (var 1) (var 0)) P L q₀ ≐
      dot mulMask (oB (matrix true side)) P L (pairT (succ q₀) q₀) := by
    unfold dot
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hv]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let v : PTm (n + 1) := var 0
    have ep : inst2 (part side (var 1) (var 0)) v (S q₀) = part side (S q₀) v := by
      simp [inst2, subst_part]
    refine (terms_at _ _ _ _ _).eqTrans ?_
    rw [ep]
    exact (congrMul (.eqRefl _) (dual_row side v (S q₀)).eqSymm).eqTrans (terms_at _ _ _ _ _).eqSymm
  have h_cols := sum_columns (Γ := Γ) mulMask (matrix true side) P (succ q₀) L q₀
  have h_each : Γ ⊢[PRAAx]
      ap2 (sumF (pB (against mulMask (matrix true side)))) (succ q₀) (pairT P (pairT L q₀)) ≐
        G * ap2 (sumF (pB (step1Matrix side))) (succ q₀) (pairT q₀ z3) := by
    refine sum_scale_bounded _ _ _ _ _ _ ?_
    ipra_enter [_hk] with [hp, hg₀, hq₀, hL, eq₀, eL] using [z3]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let k : PTm (n + 1) := var 0
    let Δ := lt k (S q₀).succ :: Γ.map Fm.shift
    refine (column_dot mulMask (matrix true side) (S P) k (S L) (S q₀)).eqTrans ?_
    have lhs_col : Δ ⊢[PRAAx]
        dot mulMask (colB (matrix true side)) (S P) (S L) (pairT k (S q₀)) ≐
          (coefficient (mobius side) (S q₀) k * quo (S q₀) k) * count (S P) (S L) (quo (S q₀) k) := by
      unfold dot count
      refine sum_scale_bounded _ _ _ _ _ _ ?_
      ipra_enter [_hv] using [subst_coefficient, subst_quo]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let v : PTm (n + 2) := var 0
      refine (terms_at _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (col_at _ _ _ _)).eqTrans ?_)
      rw [mulMask_at, matrix_at]
      simp only [weight, period, ite_true]
      dsimp only [S2, v, quo, rem]
      exact Prf.eqTrans (by ipra_ring)
        (congrMul (.eqRefl _) (both_at v (S2 (S L)) (quo (S2 (S q₀)) (S2 k))).eqSymm)
    have rhs_col : Δ ⊢[PRAAx]
        inst2 (pB (step1Matrix side)) k (pairT (S q₀) (pairT (pairT (S g₀) (S G)) (S q₀))) ≐
          coefficient (mobius side) (S q₀) k *
            ap2 (sumF scaledPairMask) (S q₀) (pairT (pairT (S g₀) (S G)) k) := by
      refine (pB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
      ipra_enter [_hu] using [subst_coefficient]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let u : PTm (n + 2) := var 0
      exact (col_at _ _ _ _).eqTrans ((step1Matrix_at side u (S2 k) (S2 (S g₀)) (S2 (S G)) (S2 (S q₀))).eqTrans
        (congrMul (.eqRefl _) (scaledPairMask_at u (S2 (S g₀)) (S2 (S G)) (S2 k)).eqSymm))
    refine lhs_col.eqTrans (Prf.eqTrans ?_ (congrMul (.eqRefl (S G)) rhs_col.eqSymm))
    ipra_cases (eq_or_ne (coefficient (mobius side) (S q₀) k) zero) as [zc, nzc]
      with [hp, hg₀, hq₀, hL, eq₀, eL]
    · exact (mul_eq_zero_of_left (mul_eq_zero_of_left zc)).eqTrans
        (mul_eq_zero_of_right (mul_eq_zero_of_left zc)).eqSymm
    · let Δ_nz := neg (coefficient (mobius side) (S q₀) k ≐ zero) :: Δ
      have eQk := divides_of_coeff side nzc
      have hk_pos := pos_of_eq_mul hq₀ (eQk.eqTrans (mul_comm _ _))
      have ePk : Δ_nz ⊢[PRAAx] S P ≐ (S g₀ * k) * quo (S q₀) k :=
        eq₀.eqTrans ((congrMul (.eqRefl (S g₀)) eQk).eqTrans (mul_assoc _ _ _).eqSymm)
      have hdual := duality hp eL ePk
      have hcancel : Δ_nz ⊢[PRAAx] quo (S q₀) k * count (S P) (S L) (quo (S q₀) k) ≐
          S G * count (S P) (S G) (S g₀ * k) := by
        refine mul_cancel hL ?_
        ipra_lc natEq hdual + 𝔞 (count (S P) (S G) (S g₀ * k)) * natEq eL
      have hre := count_scaled_reindex (G := S G) hg₀ hk_pos eq₀
      ipra_lc 𝔞 (coefficient (mobius side) (S q₀) k) * natEq hcancel +
        𝔞 (coefficient (mobius side) (S q₀) k) * 𝔞 (S G) * natEq hre
  exact h_dual.eqTrans (h_cols.eqTrans (h_each.eqTrans
    (congrMul (.eqRefl G) (fubini (step1Matrix side) q₀ (succ q₀) z3).eqSymm)))

private theorem gauss_mask_step {P g₀ q₀ G L u : PTm n}
    (hg₀ : Γ ⊢[PRAAx] g₀ ≐ succ (pred g₀))
    (hq₀ : Γ ⊢[PRAAx] q₀ ≐ succ (pred q₀))
    (hG : Γ ⊢[PRAAx] G ≐ succ (pred G))
    (eq₀ : Γ ⊢[PRAAx] P ≐ g₀ * q₀) (eL : Γ ⊢[PRAAx] P ≐ G * L) :
    Γ ⊢[PRAAx] eqb (rem (g₀ * u) G) zero * eqb (gcd u q₀) one ≐
      eqb (rem L q₀) zero * eqb (gcd u q₀) one := by
  ipra_cases (eq_or_ne (gcd u q₀) one) as [hcop, hncop] with [hg₀, hq₀, hG, eq₀, eL]
  · let Δ := (gcd u q₀ ≐ one) :: Γ
    have hQu := gcd_comm_one hq₀ hcop
    have hiff : Δ ⊢[PRAAx] eqb (rem (g₀ * u) G) zero ≐ eqb (rem L q₀) zero := by
      refine GcdFiber.eqb_iff (.impI ?_) (.impI ?_)
      · let Δ₁ := (rem (g₀ * u) G ≐ zero) :: Δ
        have ew := eq_of_dvd' (hG.wk : Δ₁ ⊢[PRAAx] _) Prf.hyp0
        have heq : Δ₁ ⊢[PRAAx] g₀ * (u * L) ≐ g₀ * (q₀ * quo (g₀ * u) G) := by
          ipra_lc 𝔞 L * natEq ew - 𝔞 (quo (g₀ * u) G) * natEq (eL.wk : Δ₁ ⊢[PRAAx] _) +
            𝔞 (quo (g₀ * u) G) * natEq (eq₀.wk : Δ₁ ⊢[PRAAx] _)
        have hdvd : Δ₁ ⊢[PRAAx] dvd q₀ (u * L) :=
          dvd_of_eq' hq₀.wk (w := quo (g₀ * u) G) (mul_cancel hg₀.wk heq)
        exact gauss hq₀.wk hQu.wk hdvd
      · let Δ₂ := (rem L q₀ ≐ zero) :: Δ
        have ew := eq_of_dvd' (hq₀.wk : Δ₂ ⊢[PRAAx] _) Prf.hyp0
        have heq : Δ₂ ⊢[PRAAx] q₀ * g₀ ≐ q₀ * (G * quo L q₀) := by
          ipra_lc -natEq (eq₀.wk : Δ₂ ⊢[PRAAx] _) + natEq (eL.wk : Δ₂ ⊢[PRAAx] _) + 𝔞 G * natEq ew
        have hg0_eq := mul_cancel hq₀.wk heq
        exact dvd_of_eq' hG.wk (w := quo L q₀ * u)
          (by ipra_lc 𝔞 u * natEq hg0_eq)
    exact congrMul hiff (.eqRefl _)
  · exact (mul_eq_zero_of_right (eqb_of_ne hncop)).eqTrans
      (mul_eq_zero_of_right (eqb_of_ne hncop)).eqSymm

/-- Master multiple-mask identity: `∑_{v < P} [L ∣ v] · C_{q₀}(v) = G · φ(q₀) · [q₀ ∣ L]`. -/
theorem sum_multiples_divisor {P g₀ q₀ G L : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (eq₀ : Γ ⊢[PRAAx] P ≐ g₀ * q₀) (eL : Γ ⊢[PRAAx] P ≐ G * L) :
    Γ ⊢[PRAAx] ZT.eq
      ((signedDot (ZB.ofNat mulMask) samples).sum P (pairT L q₀))
      (ZT.ofNat (G * phi q₀ * eqb (rem L q₀) zero)) := by
  have hg₀ := pos_of_eq_mul hp (eq₀.eqTrans (mul_comm _ _))
  have hq₀ := pos_of_eq_mul hp eq₀
  have hG := pos_of_eq_mul hp (eL.eqTrans (mul_comm _ _))
  let z3 := pairT (pairT g₀ G) q₀
  let rowZB : ZB := ⟨oB (step1Matrix true), oB (step1Matrix false)⟩
  let gMaskTot : PTm 2 := eqb (rem (fstT (fstT (var 1)) * var 0) (sndT (fstT (var 1)))) zero *
    eqb (gcd (var 0) (sndT (var 1))) one
  have hrow_eq : ZT.toZ Γ (rowZB.sum q₀ (pairT (succ q₀) z3)) =
      ZT.toZ Γ ((ZB.ofNat gMaskTot).sum q₀ z3) := by
    refine ZB.toZ_sum_congr rowZB (ZB.ofNat gMaskTot) (pairT (succ q₀) z3) z3 q₀ ?_
    ipra_enter [_hu] with [hq₀] using [z3, ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    let z3s := pairT (pairT (S g₀) (S G)) (S q₀)
    let Δ := lt u (S q₀) :: Γ.map Fm.shift
    have side_row : ∀ side : Bool, Δ ⊢[PRAAx]
        inst2 (oB (step1Matrix side)) u (pairT (S q₀).succ z3s) ≐
          eqb (rem (S g₀ * u) (S G)) zero *
            ap2 (sumF (divisorBody (mobius side))) (S q₀).succ (pairT (S q₀) u) := by
      intro side
      refine (oB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
      ipra_enter [_hk] using [z3s]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let k : PTm (n + 2) := var 0
      refine (row_at _ _ _ _).eqTrans ((step1Matrix_at side (S2 u) k (S2 (S g₀)) (S2 (S G)) (S2 (S q₀))).eqTrans ?_)
      exact Prf.eqTrans (by ipra_ring)
        (congrMul (.eqRefl _) (divisor_at (mobius side) (S2 (S q₀)) (S2 u) k).eqSymm)
    have hres := CoprimeMask.residue u (Common.one_le_of_pos hq₀)
    have hgmt : Δ ⊢[PRAAx] inst2 gMaskTot u z3s ≐
        eqb (rem (S g₀ * u) (S G)) zero * eqb (gcd u (S q₀)) one := by
      ipra_eval [gMaskTot, z3s, subst_rem, subst_gcd]
    have z0 : inst2 (zero : PTm 2) u z3s = zero := by simp [inst2]
    unfold ZT.eq ZB.val ZB.ofNat
    dsimp only [rowZB]
    rw [z0]
    have h_pos := side_row true
    have h_neg := side_row false
    dsimp only [mobius, if_true, Bool.false_eq_true, if_false] at h_pos h_neg
    ipra_lc natEq h_pos - natEq h_neg +
      𝔞 (eqb (rem (S g₀ * u) (S G)) zero) * natEq hres - natEq hgmt
  have hsum_gauss : Γ ⊢[PRAAx] ap2 (sumF gMaskTot) q₀ z3 ≐ eqb (rem L q₀) zero * phi q₀ := by
    unfold phi
    refine sum_scale_bounded _ _ _ _ _ _ ?_
    ipra_enter [_hu] with [hg₀, hq₀, hG, eq₀, eL] using [z3, subst_rem]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    let Δ := lt u (S q₀) :: Γ.map Fm.shift
    have hgmt : Δ ⊢[PRAAx] inst2 gMaskTot u (pairT (pairT (S g₀) (S G)) (S q₀)) ≐
        eqb (rem (S g₀ * u) (S G)) zero * eqb (gcd u (S q₀)) one := by
      ipra_eval [gMaskTot, subst_rem, subst_gcd]
    rw [inst2_tot]
    exact hgmt.eqTrans (gauss_mask_step hg₀ hq₀ hG eq₀ eL)
  apply ZT.derive
  rw [toZ_signedDot_ofNat, ZT.toZ_ofNat]
  dsimp only [samples]
  rw [natEq (dot_mulMask_part true hp eq₀ eL), natEq (dot_mulMask_part false hp eq₀ eL)]
  simp only [Q.mk_mul, map_mul]
  have hsub : Groth.ι (Q.mk Γ (ap2 (sumF (oB (step1Matrix true))) q₀ (pairT (succ q₀) z3))) -
      Groth.ι (Q.mk Γ (ap2 (sumF (oB (step1Matrix false))) q₀ (pairT (succ q₀) z3))) =
        ZT.toZ Γ (rowZB.sum q₀ (pairT (succ q₀) z3)) := rfl
  have hcalc : Groth.ι (Q.mk Γ G) * Groth.ι (Q.mk Γ (ap2 (sumF (oB (step1Matrix true))) q₀ (pairT (succ q₀) z3))) -
      Groth.ι (Q.mk Γ G) * Groth.ι (Q.mk Γ (ap2 (sumF (oB (step1Matrix false))) q₀ (pairT (succ q₀) z3))) =
      Groth.ι (Q.mk Γ G) * ZT.toZ Γ (rowZB.sum q₀ (pairT (succ q₀) z3)) := by
    rw [← hsub]; ring
  rw [hcalc, hrow_eq, ZB.toZ_sum_ofNat, natEq hsum_gauss]
  simp only [Q.mk_mul, map_mul]
  ring

/-! ## Step 2: Master shifted subgroup convolution identity -/

private theorem dvd_quo_gcd_iff {P c G : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hG : Γ ⊢[PRAAx] G ≐ succ (pred G))
    (hdGP : Γ ⊢[PRAAx] dvd G P) :
    let q₀ := quo P (gcd P c)
    let L := quo P G
    Γ ⊢[PRAAx] eqb (rem L q₀) zero ≐ eqb (rem c G) zero := by
  intro q₀ L
  let g₀ := gcd P c
  have hg₀ := gcd_pos (B := c) hp
  have gparts := gcd_dvd_at hg₀
  have eq₀ : Γ ⊢[PRAAx] P ≐ g₀ * q₀ := eq_of_dvd' hg₀ gparts.andE₁
  have eL : Γ ⊢[PRAAx] P ≐ G * L := eq_of_dvd' hG hdGP
  have hq₀ := pos_of_eq_mul hp eq₀
  refine GcdFiber.eqb_iff (.impI ?_) (.impI ?_)
  · let Δ₁ := (rem L q₀ ≐ zero) :: Γ
    have ew := eq_of_dvd' (hq₀.wk : Δ₁ ⊢[PRAAx] _) Prf.hyp0
    have heq : Δ₁ ⊢[PRAAx] q₀ * g₀ ≐ q₀ * (G * quo L q₀) := by
      ipra_lc -natEq (eq₀.wk : Δ₁ ⊢[PRAAx] _) + natEq (eL.wk : Δ₁ ⊢[PRAAx] _) + 𝔞 G * natEq ew
    have dg0 : Δ₁ ⊢[PRAAx] dvd G g₀ := dvd_of_eq' hG.wk (w := quo L q₀) (mul_cancel hq₀.wk heq)
    exact dvd_trans' hG.wk hg₀.wk dg0 gparts.andE₂.wk
  · let Δ₂ := (rem c G ≐ zero) :: Γ
    have dg0 := gcd_greatest' (hG.wk : Δ₂ ⊢[PRAAx] _) hdGP.wk Prf.hyp0
    have eg0 := eq_of_dvd' hG.wk dg0
    have heq : Δ₂ ⊢[PRAAx] G * L ≐ G * (q₀ * quo g₀ G) := by
      ipra_lc -natEq (eL.wk : Δ₂ ⊢[PRAAx] _) + natEq (eq₀.wk : Δ₂ ⊢[PRAAx] _) + 𝔞 q₀ * natEq eg0
    exact dvd_of_eq' hq₀.wk (w := quo g₀ G) (mul_cancel hG.wk heq)

/-- `(u, e, ⟨P, c⟩) ↦ weight true side P e * [(P / e) ∣ modSub P c u]`. -/
private def shiftedMatrix (side : Bool) : PTm 3 :=
  weight true side (fstT (var 2)) (var 1) *
    eqb (rem (modSub (fstT (var 2)) (sndT (var 2)) (var 0)) (quo (fstT (var 2)) (var 1))) zero

private theorem shiftedMatrix_at (side : Bool) (u e P c : PTm n) :
    Γ ⊢[PRAAx] inst3 (shiftedMatrix side) u e (pairT P c) ≐
      weight true side P e * eqb (rem (modSub P c u) (quo P e)) zero := by
  change Γ ⊢[PRAAx] Syn.subst ![u, e, pairT P c] (shiftedMatrix side) ≐ _
  simp only [shiftedMatrix, PTm.subst_mul, subst_weight, subst_eqb, subst_rem, subst_quo,
    subst_modSub, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, PTm.subst_zero]
  have hP := fst_pair (Γ := Γ) P c
  have hc := snd_pair (Γ := Γ) P c
  have hw : Γ ⊢[PRAAx] weight true side (fstT (pairT P c)) e ≐ weight true side P e := by
    dsimp only [weight, if_true]
    unfold coefficient
    have hi : Γ ⊢[PRAAx] inst2 (mobius side) e (succ (fstT (pairT P c))) ≐ inst2 (mobius side) e (succ P) :=
      congrInst2 (mobius side) (.eqRefl e) (congrSucc hP)
    exact congrMul (congrMul (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF hP (.eqRefl e)) (.eqRefl zero))) hi)
      (congrAp2 quoF hP (.eqRefl e))
  have hm : Γ ⊢[PRAAx]
      eqb (rem (modSub (fstT (pairT P c)) (sndT (pairT P c)) u) (quo (fstT (pairT P c)) e)) zero ≐
        eqb (rem (modSub P c u) (quo P e)) zero :=
    Common.congrEqb (congrAp2 remF
      (congrAp2 remF (congrAdd hc (congrMonus hP (congrAp2 remF (.eqRefl u) hP))) hP)
      (congrAp2 quoF hP (.eqRefl e))) (.eqRefl zero)
  exact congrMul hw hm

private theorem shifted_dual_row (side : Bool) (u P c : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftRevB (part side (var 1) (var 0))) u (pairT (pairT P c) P) ≐
      inst2 (oB (shiftedMatrix side)) u (pairT (succ P) (pairT P c)) := by
  have ep : inst2 (part side (var 1) (var 0)) (modSub P c u) P = part side P (modSub P c u) := by
    simp [inst2, subst_part]
  refine (shiftRevB_at (part side (var 1) (var 0)) P c P u).eqTrans ?_
  rw [ep]
  refine (dual_row side (modSub P c u) P).eqSymm.eqTrans ?_
  refine (oB_at _ _ _ _).eqTrans (Prf.eqSymm ((oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)))
  ipra_enter [_he] using [subst_modSub]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let e : PTm (n + 1) := var 0
  refine (row_at _ _ _ _).eqTrans ((shiftedMatrix_at side (S u) e (S P) (S c)).eqTrans ?_)
  refine Prf.eqTrans ?_ (row_at (matrix true side) (modSub (S P) (S c) (S u)) e (S P)).eqSymm
  rw [matrix_at]
  dsimp only [period, if_true]
  exact .eqRefl _

/-- Indicator `(v, ⟨d₁, P⟩) ↦ [d₁ ∣ v] · [gcd(v, P) = 1]`. -/
def coprimeMaskMul : PTm 2 :=
  eqb (rem (var 0) (fstT (var 1))) zero * eqb (gcd (var 0) (sndT (var 1))) one

theorem coprimeMaskMul_at (v d₁ P : PTm n) :
    Γ ⊢[PRAAx] inst2 coprimeMaskMul v (pairT d₁ P) ≐
      eqb (rem v d₁) zero * eqb (gcd v P) one := by
  ipra_eval [coprimeMaskMul, subst_rem, subst_gcd]

/-- `(v, d₂, ⟨⟨d₁, P⟩, q₀⟩) ↦ ([d₁ ∣ v] · coefficient (mobius s₁) P d₂ · [d₂ ∣ v]) · part s₂ q₀ v`. -/
private def step2Term (s₁ s₂ : Bool) : PTm 3 :=
  eqb (rem (var 0) (fstT (fstT (var 2)))) zero *
    coefficient (mobius s₁) (sndT (fstT (var 2))) (var 1) *
    eqb (rem (var 0) (var 1)) zero *
    part s₂ (sndT (var 2)) (var 0)

private def step2ZB3 : ZB3 :=
  ⟨step2Term true true + step2Term false false,
   step2Term true false + step2Term false true⟩

private theorem step2Term_at (s₁ s₂ : Bool) (v d₂ d₁ P q₀ : PTm n) :
    Γ ⊢[PRAAx] inst3 (step2Term s₁ s₂) v d₂ (pairT (pairT d₁ P) q₀) ≐
      eqb (rem v d₁) zero * coefficient (mobius s₁) P d₂ * eqb (rem v d₂) zero * part s₂ q₀ v := by
  let z := pairT (pairT d₁ P) q₀
  change Γ ⊢[PRAAx] Syn.subst ![v, d₂, z] (step2Term s₁ s₂) ≐ _
  simp only [step2Term, PTm.subst_mul, subst_eqb, subst_rem, subst_coefficient,
    subst_part, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, PTm.subst_zero]
  have hd₁ : Γ ⊢[PRAAx] fstT (fstT z) ≐ d₁ := (congrFst (fst_pair (pairT d₁ P) q₀)).eqTrans (fst_pair d₁ P)
  have hP : Γ ⊢[PRAAx] sndT (fstT z) ≐ P := (congrSnd (fst_pair (pairT d₁ P) q₀)).eqTrans (snd_pair d₁ P)
  have hq₀ : Γ ⊢[PRAAx] sndT z ≐ q₀ := snd_pair (pairT d₁ P) q₀
  have hc : Γ ⊢[PRAAx] coefficient (mobius s₁) (sndT (fstT z)) d₂ ≐ coefficient (mobius s₁) P d₂ := by
    unfold coefficient
    have hi : Γ ⊢[PRAAx] inst2 (mobius s₁) d₂ (succ (sndT (fstT z))) ≐ inst2 (mobius s₁) d₂ (succ P) :=
      congrInst2 (mobius s₁) (.eqRefl d₂) (congrSucc hP)
    exact congrMul (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF hP (.eqRefl d₂)) (.eqRefl zero))) hi
  have hp : Γ ⊢[PRAAx] part s₂ (sndT z) v ≐ part s₂ q₀ v := by
    unfold part
    exact congrAp2 _ (congrSucc hq₀) (congrPairT hq₀ (.eqRefl v))
  exact congrMul (congrMul (congrMul
    (Common.congrEqb (congrAp2 remF (.eqRefl v) hd₁) (.eqRefl zero)) hc) (.eqRefl _)) hp

private theorem step2ZB3_val (v d₂ d₁ P q₀ : PTm n) :
    ZT.toZ Γ (step2ZB3.val v d₂ (pairT (pairT d₁ P) q₀)) =
      (Groth.ι (Q.mk Γ (coefficient (mobius true) P d₂)) -
        Groth.ι (Q.mk Γ (coefficient (mobius false) P d₂))) *
      Groth.ι (Q.mk Γ (eqb (rem v d₁) zero * eqb (rem v d₂) zero)) *
      ZT.toZ Γ (signed q₀ v) := by
  have e_add : ∀ a b : PTm 3, inst3 (a + b) v d₂ (pairT (pairT d₁ P) q₀) =
      inst3 a v d₂ (pairT (pairT d₁ P) q₀) + inst3 b v d₂ (pairT (pairT d₁ P) q₀) := by
    intros; simp [inst3]
  show Groth.ι (Q.mk Γ (inst3 (step2Term true true + step2Term false false) v d₂ (pairT (pairT d₁ P) q₀))) -
      Groth.ι (Q.mk Γ (inst3 (step2Term true false + step2Term false true) v d₂ (pairT (pairT d₁ P) q₀))) = _
  rw [e_add, e_add]
  simp only [Q.mk_add, map_add]
  rw [natEq (step2Term_at true true v d₂ d₁ P q₀), natEq (step2Term_at false false v d₂ d₁ P q₀),
    natEq (step2Term_at true false v d₂ d₁ P q₀), natEq (step2Term_at false true v d₂ d₁ P q₀)]
  simp only [ZT.toZ, signed, Q.mk_mul, map_mul]
  ring

private theorem toZ_scaleZB_ofNat (c : ZB) (k i y : PTm n) :
    ZT.toZ Γ ((ZB.scaleZB c).val i (pairT (pairT k zero) y)) =
      Groth.ι (Q.mk Γ k) * ZT.toZ Γ (c.val i y) := by
  let z := pairT (pairT k zero) y
  have ha : Γ ⊢[PRAAx] fstT (fstT z) ≐ k :=
    (congrFst (fst_pair (pairT k zero) y)).eqTrans (fst_pair k zero)
  have hb : Γ ⊢[PRAAx] sndT (fstT z) ≐ zero :=
    (congrSnd (fst_pair (pairT k zero) y)).eqTrans (snd_pair k zero)
  have hy : Γ ⊢[PRAAx] sndT z ≐ y := snd_pair (pairT k zero) y
  have hpart : ∀ f g : PTm 2, Γ ⊢[PRAAx]
      inst2 (addBody (fstT (fstT (var 1)) * sndB f) (sndT (fstT (var 1)) * sndB g)) i z ≐
        k * inst2 f i y + zero * inst2 g i y := by
    intro f g
    rw [inst2_addBody]
    have em1 : inst2 (fstT (fstT (var 1)) * sndB f) i z =
        inst2 (fstT (fstT (var 1))) i z * inst2 (sndB f) i z := by simp [inst2]
    have em2 : inst2 (sndT (fstT (var 1)) * sndB g) i z =
        inst2 (sndT (fstT (var 1))) i z * inst2 (sndB g) i z := by simp [inst2]
    rw [em1, em2, inst2_sndB, inst2_sndB]
    have ea : inst2 (fstT (fstT (var 1))) i z = fstT (fstT z) := by simp [inst2]
    have eb : inst2 (sndT (fstT (var 1))) i z = sndT (fstT z) := by simp [inst2]
    rw [ea, eb]
    exact congrAdd (congrMul ha (congrInst2 f (.eqRefl i) hy))
      (congrMul hb (congrInst2 g (.eqRefl i) hy))
  rw [ZB.toZ_val, ZB.toZ_val]
  dsimp only [ZB.scaleZB]
  rw [natEq (hpart c.pos c.neg), natEq (hpart c.neg c.pos)]
  simp only [Q.mk_add, Q.mk_mul, Q.mk_zero, map_add, map_mul, map_zero]; ring

/-- Master shifted subgroup convolution identity:
`φ(q₀) · F₁ · ∑_{u < P} [F₁ ∣ u] · C_P(modSub P c u) = P · ∑_{v < P} [d₁ ∣ v] · [gcd(v, P) = 1] · C_{q₀}(v)`
with `q₀ = P / gcd(P, c)`. -/
theorem shifted_multiple_conv {P d₁ F₁ : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (eF : Γ ⊢[PRAAx] P ≐ d₁ * F₁) (c : PTm n) :
    let q₀ := quo P (gcd P c)
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (phi q₀ * F₁) * cyclicConv (ZB.ofNat mulMask) samples P c F₁ P)
      (ZT.ofNat P * (signedDot (ZB.ofNat coprimeMaskMul) samples).sum P (pairT (pairT d₁ P) q₀)) := by
  intro q₀_let
  dsimp only [q₀_let]
  have hg₀ : Γ ⊢[PRAAx] gcd P c ≐ succ (pred (gcd P c)) := gcd_pos (B := c) hp
  have eq₀ : Γ ⊢[PRAAx] P ≐ gcd P c * quo P (gcd P c) := eq_of_dvd' hg₀ (gcd_dvd_at hg₀).andE₁
  have hdiv_all : Γ ⊢[PRAAx] Fm.all (var 0 ≐ succ (pred (var 0)) ⟶
      dvd (var 0) (Syn.shift P) ⟶
      eqb (rem (quo (Syn.shift P) (var 0)) (Syn.shift (quo P (gcd P c)))) zero ≐
        eqb (rem (Syn.shift c) (var 0)) zero) := by
    refine .allI (.impI (.impI ?_))
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ₀ : List (Fm PTm (n + 1)) :=
      dvd (var 0) (Syn.shift P) :: (var 0 ≐ succ (pred (var 0))) :: Γ.map Fm.shift
    have hp' : Δ₀ ⊢[PRAAx] S P ≐ succ (pred (S P)) := by
      simpa [Δ₀, S, Fm.shift, Syn.shift] using hp.shift.wk.wk
    have hq : Syn.shift (quo P (gcd P c)) = quo (S P) (gcd (S P) (S c)) := by
      simp only [S, Syn.shift, subst_quo, subst_gcd]
    rw [hq]
    exact dvd_quo_gcd_iff (c := S c) hp' (Prf.hyp (List.Mem.tail _ (List.Mem.head _))) Prf.hyp0
  generalize quo P (gcd P c) = q₀ at eq₀ hdiv_all ⊢
  generalize gcd P c = g₀ at hg₀ eq₀
  have hF₁ := pos_of_eq_mul hp eF
  let z3 := pairT (pairT d₁ P) q₀
  -- 1. Expand LHS by columns `d₂ < succ P`
  have lhs_dot : ∀ side : Bool, Γ ⊢[PRAAx]
      dot mulMask (shiftRevB (part side (var 1) (var 0))) P F₁ (pairT (pairT P c) P) ≐
        ap2 (sumF (pB (against mulMask (shiftedMatrix side)))) (succ P)
          (pairT P (pairT F₁ (pairT P c))) := by
    intro side
    refine Prf.eqTrans ?_ (sum_columns mulMask (shiftedMatrix side) P (succ P) F₁ (pairT P c))
    unfold dot
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hu]
    exact (terms_at _ _ _ _ _).eqTrans
      ((congrMul (.eqRefl _) (shifted_dual_row side _ _ _)).eqTrans (terms_at _ _ _ _ _).eqSymm)
  let colDiffZB : ZB :=
    ⟨pB (against mulMask (shiftedMatrix true)),
     pB (against mulMask (shiftedMatrix false))⟩
  have h_lhs : ZT.toZ Γ (ZT.ofNat (phi q₀ * F₁) * cyclicConv (ZB.ofNat mulMask) samples P c F₁ P) =
      Groth.ι (Q.mk Γ (phi q₀ * F₁)) *
        ZT.toZ Γ (colDiffZB.sum (succ P) (pairT P (pairT F₁ (pairT P c)))) := by
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    unfold cyclicConv
    rw [toZ_signedDot_ofNat]
    dsimp only [samples, shiftRevZB]
    rw [natEq (lhs_dot true), natEq (lhs_dot false)]
    rfl
  -- 2. Match `φ(q₀) * F₁ * colDiffZB` with `P * step2ZB3.cols` term-by-term over `d₂ < succ P`
  have h_cols_match :
      Groth.ι (Q.mk Γ (phi q₀ * F₁)) *
        ZT.toZ Γ (colDiffZB.sum (succ P) (pairT P (pairT F₁ (pairT P c)))) =
      Groth.ι (Q.mk Γ P) * ZT.toZ Γ (step2ZB3.cols.sum (succ P) (pairT P z3)) := by
    rw [← ZT.toZ_ofNat (Γ := Γ) (phi q₀ * F₁),
      ← ZB.toZ_sum_scaleZB colDiffZB (ZT.ofNat (phi q₀ * F₁)) (succ P) (pairT P (pairT F₁ (pairT P c))),
      ← ZT.toZ_ofNat (Γ := Γ) P,
      ← ZB.toZ_sum_scaleZB step2ZB3.cols (ZT.ofNat P) (succ P) (pairT P z3)]
    refine ZB.toZ_sum_congr _ _ _ _ (succ P) ?_
    ipra_enter [_hd₂] with [hp, eF, eq₀, hF₁] using [z3, subst_phi, ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let d₂ : PTm (n + 1) := var 0
    let z3s := pairT (pairT (S d₁) (S P)) (S q₀)
    let Δ := lt d₂ (S P).succ :: Γ.map Fm.shift
    apply ZT.derive
    change ZT.toZ Δ
        ((ZB.scaleZB colDiffZB).val d₂
          (pairT (pairT (phi (S q₀) * S F₁) zero) (pairT (S P) (pairT (S F₁) (pairT (S P) (S c)))))) =
      ZT.toZ Δ ((ZB.scaleZB step2ZB3.cols).val d₂ (pairT (pairT (S P) zero) (pairT (S P) z3s)))
    rw [toZ_scaleZB_ofNat, toZ_scaleZB_ofNat, ZT.toZ_eq (ZB3.cols_val step2ZB3 d₂ (S P) z3s)]
    have col_eval : ∀ side : Bool, Δ ⊢[PRAAx]
        inst2 (pB (against mulMask (shiftedMatrix side))) d₂
          (pairT (S P) (pairT (S F₁) (pairT (S P) (S c)))) ≐
        (coefficient (mobius side) (S P) d₂ * quo (S P) d₂) *
          shiftedCount (S P) (S c) (S F₁) (quo (S P) d₂) := by
      intro side
      refine (column_dot mulMask (shiftedMatrix side) (S P) d₂ (S F₁) (pairT (S P) (S c))).eqTrans ?_
      unfold dot shiftedCount
      refine sum_scale_bounded _ _ _ _ _ _ ?_
      ipra_enter [_hu] using [subst_coefficient, subst_quo]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let u : PTm (n + 2) := var 0
      refine (terms_at _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (col_at _ _ _ _)).eqTrans ?_)
      rw [mulMask_at]
      refine (congrMul (.eqRefl _) (shiftedMatrix_at side u (S2 d₂) (S2 (S P)) (S2 (S c)))).eqTrans ?_
      simp only [weight, ite_true]
      dsimp only [S2, u, quo, rem]
      exact Prf.eqTrans (by ipra_ring)
        (congrMul (.eqRefl _)
          (shiftedBoth_at (S2 (S P)) (S2 (S c)) (S2 (S F₁)) (quo (S2 (S P)) (S2 d₂)) u).eqSymm)
    let d1d2Mask : PTm 2 := eqb (rem (var 0) (fstT (var 1))) zero * eqb (rem (var 0) (sndT (var 1))) zero
    have h_colBody : ZT.toZ Δ (step2ZB3.colBody.sum (S P) (pairT d₂ z3s)) =
        (Groth.ι (Q.mk Δ (coefficient (mobius true) (S P) d₂)) -
          Groth.ι (Q.mk Δ (coefficient (mobius false) (S P) d₂))) *
        ZT.toZ Δ ((signedDot (ZB.ofNat d1d2Mask) samples).sum (S P) (pairT (pairT (S d₁) d₂) (S q₀))) := by
      let cZ : ZT (n + 1) := ⟨coefficient (mobius true) (S P) d₂, coefficient (mobius false) (S P) d₂⟩
      have hsc := ZB.toZ_sum_scale (Γ := Δ) step2ZB3.colBody (signedDot (ZB.ofNat d1d2Mask) samples)
        cZ (S P) (pairT d₂ z3s) (pairT (pairT (S d₁) d₂) (S q₀))
      refine hsc ?_
      ipra_enter [_hv] using [z3s, ZB.subst_val]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let v : PTm (n + 2) := var 0
      let Δ₂ := lt v (S2 (S P)) :: Δ.map Fm.shift
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.colBody_val step2ZB3 v (S2 d₂) (pairT (pairT (S2 (S d₁)) (S2 (S P))) (S2 (S q₀)))),
        step2ZB3_val, ZT.toZ_mul,
        ZT.toZ_eq (signedDot_val (ZB.ofNat d1d2Mask) samples v (pairT (S2 (S d₁)) (S2 d₂)) (S2 (S q₀))),
        ZT.toZ_mul, samples_at]
      have hd12 : Δ₂ ⊢[PRAAx] inst2 d1d2Mask v (pairT (S2 (S d₁)) (S2 d₂)) ≐
          eqb (rem v (S2 (S d₁))) zero * eqb (rem v (S2 d₂)) zero := by
        ipra_eval [d1d2Mask, subst_rem]
      have hcZ : ZT.toZ Δ₂ (cZ.subst (fun i => var i.succ)) =
          Groth.ι (Q.mk Δ₂ (coefficient (mobius true) (S2 (S P)) (S2 d₂))) -
            Groth.ι (Q.mk Δ₂ (coefficient (mobius false) (S2 (S P)) (S2 d₂))) := by
        simp [cZ, S2, ZT.subst, ZT.toZ, subst_coefficient]
      have hdZ : ZT.toZ Δ₂ ((ZB.ofNat d1d2Mask).val v (pairT (S2 (S d₁)) (S2 d₂))) =
          Groth.ι (Q.mk Δ₂ (eqb (rem v (S2 (S d₁))) zero * eqb (rem v (S2 d₂)) zero)) := by
        have z0 : inst2 (zero : PTm 2) v (pairT (S2 (S d₁)) (S2 d₂)) = zero := by simp [inst2]
        show Groth.ι (Q.mk Δ₂ (inst2 d1d2Mask v (pairT (S2 (S d₁)) (S2 d₂)))) -
          Groth.ι (Q.mk Δ₂ (inst2 (zero : PTm 2) v (pairT (S2 (S d₁)) (S2 d₂)))) = _
        rw [z0, natEq hd12]; simp
      rw [hcZ, hdZ]
      ring
    rw [h_colBody, ZB.toZ_val]
    dsimp only [colDiffZB]
    rw [natEq (col_eval true), natEq (col_eval false)]
    simp only [Q.mk_mul, map_mul]
    have key_step :
        (Groth.ι (Q.mk Δ (coefficient (mobius true) (S P) d₂)) -
          Groth.ι (Q.mk Δ (coefficient (mobius false) (S P) d₂))) *
        (Groth.ι (Q.mk Δ (phi (S q₀))) * Groth.ι (Q.mk Δ (S F₁)) *
          (Groth.ι (Q.mk Δ (quo (S P) d₂)) *
            Groth.ι (Q.mk Δ (shiftedCount (S P) (S c) (S F₁) (quo (S P) d₂))))) =
        (Groth.ι (Q.mk Δ (coefficient (mobius true) (S P) d₂)) -
          Groth.ι (Q.mk Δ (coefficient (mobius false) (S P) d₂))) *
        (Groth.ι (Q.mk Δ (S P)) *
          ZT.toZ Δ ((signedDot (ZB.ofNat d1d2Mask) samples).sum (S P) (pairT (pairT (S d₁) d₂) (S q₀)))) := by
      let cZ : ZT (n + 1) := ⟨coefficient (mobius true) (S P) d₂, coefficient (mobius false) (S P) d₂⟩
      have h_eq : Δ ⊢[PRAAx] ZT.eq
          (cZ * ZT.ofNat (phi (S q₀) * S F₁ * (quo (S P) d₂ * shiftedCount (S P) (S c) (S F₁) (quo (S P) d₂))))
          (cZ * (ZT.ofNat (S P) * (signedDot (ZB.ofNat d1d2Mask) samples).sum (S P) (pairT (pairT (S d₁) d₂) (S q₀)))) := by
        ipra_cases (zero_or_succ d₂) as [zd₂, posd₂] with [hp, eF, eq₀, hF₁]
        · have zt := coefficient_zero_index true (S P) d₂ zd₂
          have zf := coefficient_zero_index false (S P) d₂ zd₂
          apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_mul]
          simp only [cZ, ZT.toZ]
          rw [natEq zt, natEq zf]; simp
        · ipra_cases (eq_or_ne (rem (S P) d₂) zero) as [dvd2, ndvd2] with [hp, eF, eq₀, hF₁, posd₂]
          · let Δ_dvd := (rem (S P) d₂ ≐ zero) :: (d₂ ≐ (pred d₂).succ) :: Δ
            let F₂ := quo (S P) d₂
            have eF₂ : Δ_dvd ⊢[PRAAx] S P ≐ d₂ * F₂ := eq_of_dvd' posd₂ dvd2
            let G := gcd (S F₁) F₂
            have hG := gcd_pos (B := F₂) hF₁
            have gparts := gcd_dvd_at hG
            have hdGP : Δ_dvd ⊢[PRAAx] dvd G (S P) :=
              dvd_trans' hG hF₁ gparts.andE₁ (dvd_of_eq' hF₁ (eF.eqTrans (mul_comm _ _)))
            let L := quo (S P) G
            have eL : Δ_dvd ⊢[PRAAx] S P ≐ G * L := eq_of_dvd' hG hdGP
            have hsd := shifted_duality (c := S c) hp eF eF₂
            have heqb : Δ_dvd ⊢[PRAAx] eqb (rem L (S q₀)) zero ≐ eqb (rem (S c) G) zero := by
              have hd_sh : Δ_dvd ⊢[PRAAx] Fm.all (var 0 ≐ succ (pred (var 0)) ⟶
                  dvd (var 0) (Syn.shift (S P)) ⟶
                  eqb (rem (quo (Syn.shift (S P)) (var 0)) (Syn.shift (S q₀))) zero ≐
                    eqb (rem (Syn.shift (S c)) (var 0)) zero) := by
                have hs : (Fm.all (var 0 ≐ succ (pred (var 0)) ⟶
                    dvd (var 0) (Syn.shift P) ⟶
                    eqb (rem (quo (Syn.shift P) (var 0)) (Syn.shift q₀)) zero ≐
                      eqb (rem (Syn.shift c) (var 0)) zero)).shift =
                  Fm.all (var 0 ≐ succ (pred (var 0)) ⟶
                    dvd (var 0) (Syn.shift (S P)) ⟶
                    eqb (rem (quo (Syn.shift (S P)) (var 0)) (Syn.shift (S q₀))) zero ≐
                      eqb (rem (Syn.shift (S c)) (var 0)) zero) := by
                  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_eqb,
                    subst_rem, subst_quo, dvd, PTm.subst_pred, Syn.subst_var, Syn.up_zero,
                    Syn.up_succ, Syn.subst_shift, Syn.shift_subst,
                    ConciseIPRA.PTm.subst_succ, PTm.subst_zero, S]
                exact (hs ▸ hdiv_all.shift).wk.wk.wk
              have hinst := Prf.allE G hd_sh
              have hi_eq : (var 0 ≐ succ (pred (var 0)) ⟶
                  dvd (var 0) (Syn.shift (S P)) ⟶
                  eqb (rem (quo (Syn.shift (S P)) (var 0)) (Syn.shift (S q₀))) zero ≐
                    eqb (rem (Syn.shift (S c)) (var 0)) zero).subst (Syn.inst G) =
                (G ≐ succ (pred G) ⟶ dvd G (S P) ⟶
                  eqb (rem L (S q₀)) zero ≐ eqb (rem (S c) G) zero) := by
                simp only [Fm.subst_imp, Fm.subst_eq, subst_eqb, subst_rem, subst_quo, dvd,
                  PTm.subst_pred, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
                  ConciseIPRA.PTm.subst_succ, PTm.subst_zero, L]
              exact ((hi_eq ▸ hinst).impE hG).impE hdGP
            have hnat : Δ_dvd ⊢[PRAAx] phi (S q₀) * S F₁ * (F₂ * shiftedCount (S P) (S c) (S F₁) F₂) ≐
                S P * (G * phi (S q₀) * eqb (rem L (S q₀)) zero) := by
              unfold amount at hsd
              ipra_lc 𝔞 (phi (S q₀)) * natEq hsd - 𝔞 (S P) * 𝔞 G * 𝔞 (phi (S q₀)) * natEq heqb
            have hstep1 := sum_multiples_divisor hp eq₀ eL
            have hmask_all : Δ_dvd ⊢[PRAAx] Fm.all
                (eqb (rem (var 0) (Syn.shift L)) zero ≐
                  eqb (rem (var 0) (Syn.shift (S d₁))) zero * eqb (rem (var 0) (Syn.shift d₂)) zero) := by
              refine .allI ?_
              let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
              let v : PTm (n + 2) := var 0
              have hp2 : (Δ_dvd.map Fm.shift) ⊢[PRAAx] S2 (S P) ≐ succ (pred (S2 (S P))) := by
                simpa [Δ_dvd, Δ, d₂, S2, S, Fm.shift, Syn.shift, List.map_cons, List.map_map] using hp.shift
              have eF' : (Δ_dvd.map Fm.shift) ⊢[PRAAx] S2 (S P) ≐ S2 (S d₁) * S2 (S F₁) := by
                simpa [Δ_dvd, Δ, d₂, S2, S, Fm.shift, Syn.shift, List.map_cons, List.map_map] using eF.shift
              have eF₂' : (Δ_dvd.map Fm.shift) ⊢[PRAAx] S2 (S P) ≐ S2 d₂ * S2 F₂ := by
                simpa [S2, Fm.shift, Syn.shift] using eF₂.shift
              have eL' : (Δ_dvd.map Fm.shift) ⊢[PRAAx] S2 (S P) ≐ gcd (S2 (S F₁)) (S2 F₂) * Syn.shift L := by
                have h1 : (Δ_dvd.map Fm.shift) ⊢[PRAAx] S2 (S P) ≐ S2 G * Syn.shift L := by
                  simpa [S2, Fm.shift, Syn.shift] using eL.shift
                have hG_sh : S2 G = gcd (S2 (S F₁)) (S2 F₂) :=
                  subst_gcd (fun i => var i.succ) (S F₁) F₂
                rwa [hG_sh] at h1
              exact (multiple_mask v hp2 (eL'.eqTrans (mul_comm _ _))).eqTrans
                (gcd_mask v hp2 eF' eF₂').eqSymm
            generalize L = L₀ at hmask_all hstep1 hnat ⊢
            have hmask_sum : Δ_dvd ⊢[PRAAx] ZT.eq
                ((signedDot (ZB.ofNat mulMask) samples).sum (S P) (pairT L₀ (S q₀)))
                ((signedDot (ZB.ofNat d1d2Mask) samples).sum (S P) (pairT (pairT (S d₁) d₂) (S q₀))) := by
              refine ZT.derive (ZB.toZ_sum_congr _ _ _ _ (S P) ?_)
              ipra_enter [_hv] using [ZB.subst_val]
              let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
              let v : PTm (n + 2) := var 0
              let Δ_v := lt v (S2 (S P)) :: Δ_dvd.map Fm.shift
              have hmask_v : Δ_v ⊢[PRAAx] eqb (rem v (S2 L₀)) zero ≐
                  eqb (rem v (S2 (S d₁))) zero * eqb (rem v (S2 d₂)) zero := by
                have hi_eq : (eqb (rem (var 0) (Syn.shift (S2 L₀))) zero ≐
                    eqb (rem (var 0) (Syn.shift (S2 (S d₁)))) zero *
                      eqb (rem (var 0) (Syn.shift (S2 d₂))) zero).subst (Syn.inst v) =
                  (eqb (rem v (S2 L₀)) zero ≐
                    eqb (rem v (S2 (S d₁))) zero * eqb (rem v (S2 d₂)) zero) := by
                  simp only [Fm.subst_eq, PTm.subst_mul, subst_eqb, subst_rem, Syn.subst_var,
                    Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero]
                have hsh : (Fm.all (eqb (rem (var 0) (Syn.shift L₀)) zero ≐
                    eqb (rem (var 0) (Syn.shift (S d₁))) zero *
                      eqb (rem (var 0) (Syn.shift d₂)) zero)).shift =
                  Fm.all (eqb (rem (var 0) (Syn.shift (S2 L₀))) zero ≐
                    eqb (rem (var 0) (Syn.shift (S2 (S d₁)))) zero *
                      eqb (rem (var 0) (Syn.shift (S2 d₂))) zero) := by
                  simp only [Fm.shift, Fm.subst_all, Fm.subst_eq, PTm.subst_mul, subst_eqb,
                    subst_rem, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift,
                    Syn.shift_subst, PTm.subst_zero, S2]
                have hinst' := Prf.allE v ((hsh ▸ hmask_all.shift).wk : Δ_v ⊢[PRAAx] _)
                exact hi_eq ▸ hinst'
              have hd12 : Δ_v ⊢[PRAAx] inst2 d1d2Mask v (pairT (S2 (S d₁)) (S2 d₂)) ≐
                  eqb (rem v (S2 (S d₁))) zero * eqb (rem v (S2 d₂)) zero := by
                ipra_eval [d1d2Mask, subst_rem]
              apply ZT.derive
              rw [ZT.toZ_eq (signedDot_val (ZB.ofNat mulMask) samples v (S2 L₀) (S2 (S q₀))),
                ZT.toZ_eq (signedDot_val (ZB.ofNat d1d2Mask) samples v (pairT (S2 (S d₁)) (S2 d₂)) (S2 (S q₀))),
                ZT.toZ_mul, ZT.toZ_mul]
              have hm1 : ZT.toZ Δ_v ((ZB.ofNat mulMask).val v (S2 L₀)) =
                  ZT.toZ Δ_v ((ZB.ofNat d1d2Mask).val v (pairT (S2 (S d₁)) (S2 d₂))) := by
                have z1 : inst2 (zero : PTm 2) v (S2 L₀) = zero := by simp [inst2]
                have z2 : inst2 (zero : PTm 2) v (pairT (S2 (S d₁)) (S2 d₂)) = zero := by simp [inst2]
                show Groth.ι (Q.mk Δ_v (inst2 mulMask v (S2 L₀))) - Groth.ι (Q.mk Δ_v (inst2 (zero : PTm 2) v (S2 L₀))) =
                  Groth.ι (Q.mk Δ_v (inst2 d1d2Mask v (pairT (S2 (S d₁)) (S2 d₂)))) -
                    Groth.ι (Q.mk Δ_v (inst2 (zero : PTm 2) v (pairT (S2 (S d₁)) (S2 d₂))))
                rw [z1, z2, mulMask_at, natEq (hmask_v.eqTrans hd12.eqSymm)]
              rw [hm1]
            apply ZT.derive
            simp only [ZT.toZ_mul, ZT.toZ_ofNat]
            have h_nat_z : Groth.ι (Q.mk Δ_dvd (phi (S q₀) * S F₁ * (F₂ * shiftedCount (S P) (S c) (S F₁) F₂))) =
                Groth.ι (Q.mk Δ_dvd (S P)) * ZT.toZ Δ_dvd (ZT.ofNat (G * phi (S q₀) * eqb (rem L₀ (S q₀)) zero)) := by
              rw [natEq hnat, ZT.toZ_ofNat]; simp only [Q.mk_mul, map_mul]
            rw [h_nat_z, ← ZT.toZ_eq hstep1, ZT.toZ_eq hmask_sum]
          · have zt := coefficient_nondivisor true (S P) d₂ ndvd2
            have zf := coefficient_nondivisor false (S P) d₂ ndvd2
            apply ZT.derive
            rw [ZT.toZ_mul, ZT.toZ_mul]
            simp only [cZ, ZT.toZ]
            rw [natEq zt, natEq zf]; simp
      have hz := ZT.toZ_eq h_eq
      simp only [cZ, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at hz
      have hcz : ZT.toZ Δ ⟨coefficient (mobius true) (S P) d₂, coefficient (mobius false) (S P) d₂⟩ =
          Groth.ι (Q.mk Δ (coefficient (mobius true) (S P) d₂)) -
            Groth.ι (Q.mk Δ (coefficient (mobius false) (S P) d₂)) := rfl
      rw [hcz] at hz
      exact hz
    linear_combination key_step
  -- 3. Swap `d₂ < succ P` and `v < P` via `ZB3.toZ_fubini` and collapse `d₂` via `CoprimeMask.residue`
  have h_rows_match : ZT.toZ Γ (step2ZB3.rows.sum P (pairT (succ P) z3)) =
      ZT.toZ Γ ((signedDot (ZB.ofNat coprimeMaskMul) samples).sum P (pairT (pairT d₁ P) q₀)) := by
    refine ZB.toZ_sum_congr _ _ _ _ P ?_
    ipra_enter [_hv] with [hp] using [z3, ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let v : PTm (n + 1) := var 0
    let Δ := lt v (S P) :: Γ.map Fm.shift
    let z3s := pairT (pairT (S d₁) (S P)) (S q₀)
    apply ZT.derive
    rw [ZT.toZ_eq (ZB3.rows_val step2ZB3 v (S P).succ z3s),
      ZT.toZ_eq (signedDot_val (ZB.ofNat coprimeMaskMul) samples v (pairT (S d₁) (S P)) (S q₀)),
      ZT.toZ_mul, samples_at]
    let divZB : ZB := ⟨divisorBody positiveMobius, divisorBody negativeMobius⟩
    have hsc := ZB.toZ_sum_scale (Γ := Δ)
      step2ZB3.rowBody divZB (ZT.ofNat (eqb (rem v (S d₁)) zero) * signed (S q₀) v)
      (S P).succ (pairT v z3s) (pairT (S P) v)
    rw [hsc ?_]
    · have hres := CoprimeMask.residue v (Common.one_le_of_pos hp)
      have hdiv_toZ : ZT.toZ Δ (divZB.sum (S P).succ (pairT (S P) v)) =
          Groth.ι (Q.mk Δ (eqb (gcd v (S P)) one)) := by
        have h' := natEq hres
        simp only [Q.mk_add, map_add] at h'
        rw [ZB.toZ_sum]
        dsimp only [divZB]
        linear_combination h'
      have hcmm : ZT.toZ Δ ((ZB.ofNat coprimeMaskMul).val v (pairT (S d₁) (S P))) =
          Groth.ι (Q.mk Δ (eqb (rem v (S d₁)) zero)) * Groth.ι (Q.mk Δ (eqb (gcd v (S P)) one)) := by
        have z0 : inst2 (zero : PTm 2) v (pairT (S d₁) (S P)) = zero := by simp [inst2]
        show Groth.ι (Q.mk Δ (inst2 coprimeMaskMul v (pairT (S d₁) (S P)))) -
          Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) v (pairT (S d₁) (S P)))) = _
        rw [z0, natEq (coprimeMaskMul_at v (S d₁) (S P))]
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero]; ring
      rw [hdiv_toZ, hcmm, ZT.toZ_mul, ZT.toZ_ofNat]
      ring
    · ipra_enter [_hd₂] using [z3s, ZB.subst_val, subst_rem]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let d₂ : PTm (n + 2) := var 0
      let Δ₂ := lt d₂ (S2 (S P)).succ :: Δ.map Fm.shift
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.rowBody_val step2ZB3 (S2 v) d₂ (pairT (pairT (S2 (S d₁)) (S2 (S P))) (S2 (S q₀)))),
        step2ZB3_val]
      have hdiv_val : ZT.toZ Δ₂ (divZB.val d₂ (pairT (S2 (S P)) (S2 v))) =
          (Groth.ι (Q.mk Δ₂ (coefficient (mobius true) (S2 (S P)) d₂)) -
            Groth.ι (Q.mk Δ₂ (coefficient (mobius false) (S2 (S P)) d₂))) *
          Groth.ι (Q.mk Δ₂ (eqb (rem (S2 v) d₂) zero)) := by
        rw [ZB.toZ_val]
        simp only [divZB, mobius, ite_true, Bool.false_eq_true, ite_false]
        rw [natEq (divisor_at positiveMobius (S2 (S P)) (S2 v) d₂),
          natEq (divisor_at negativeMobius (S2 (S P)) (S2 v) d₂)]
        simp only [Q.mk_mul, map_mul]; ring
      dsimp only [S2, d₂, Δ₂, one, rem, quo] at hdiv_val ⊢
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, hdiv_val]
      simp only [Q.mk_mul, map_mul]; ring
  apply ZT.derive
  rw [h_lhs, h_cols_match, ← ZB3.toZ_fubini step2ZB3 P (succ P) z3, h_rows_match,
    ZT.toZ_mul, ZT.toZ_ofNat]

/-! ## Main theorems: subgroup annihilation, Hölder's formula, projector idempotence, and scalar readout -/

/-- Subgroup annihilation `(P E) * (d H_d) = 0`: for `P ≐ d * F` with `d ≥ 2`,
`∑_{u < P} [F ∣ u] · C_P(modSub P c u) = 0`. -/
theorem subgroup_annihilate {P d F : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (eF : Γ ⊢[PRAAx] P ≐ d * F) (hd2 : Γ ⊢[PRAAx] le two d) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (cyclicConv (ZB.ofNat mulMask) samples P c F P) (ZT.ofNat zero) := by
  have hg₀ := gcd_pos (B := c) hp
  have eq₀ : Γ ⊢[PRAAx] P ≐ gcd P c * quo P (gcd P c) := eq_of_dvd' hg₀ (gcd_dvd_at hg₀).andE₁
  have hq₀ := pos_of_eq_mul hp eq₀
  have hF := pos_of_eq_mul hp eF
  have hd_pos := AnalyticNumberTheory.Euler.N_pos hd2
  have hdP : Γ ⊢[PRAAx] dvd d P := dvd_of_eq' hd_pos eF
  have hphiQ : Γ ⊢[PRAAx] phi (quo P (gcd P c)) ≐ succ (pred (phi (quo P (gcd P c)))) :=
    AnalyticNumberTheory.Order.phi_pos hq₀
  have hK := pos_mul hphiQ hF
  have hmaster : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (phi (quo P (gcd P c)) * F) * cyclicConv (ZB.ofNat mulMask) samples P c F P)
      (ZT.ofNat P * (signedDot (ZB.ofNat coprimeMaskMul) samples).sum P (pairT (pairT d P) (quo P (gcd P c)))) :=
    shifted_multiple_conv hp eF c
  generalize quo P (gcd P c) = q₀ at eq₀ hq₀ hphiQ hK hmaster
  have hrhs_zero : ZT.toZ Γ ((signedDot (ZB.ofNat coprimeMaskMul) samples).sum P (pairT (pairT d P) q₀)) = 0 := by
    refine ZB.toZ_sum_zero_of_all _ P _ ?_
    ipra_enter [_hv] with [hd2, hdP] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let v : PTm (n + 1) := var 0
    let Δ := lt v (S P) :: Γ.map Fm.shift
    have hle := PhiUpper.tot_mul_le (k := v) hd2 hdP
    have hprod0 : Δ ⊢[PRAAx] eqb (rem v (S d)) zero * eqb (gcd v (S P)) one ≐ zero := by
      ipra_cases (eq_or_ne (rem v (S d)) zero) as [hz, hnz] with [hle]
      · have h1 := eqb_of_eq hz
        ipra_cases (Common.eqb_zero_or_one (gcd v (S P)) one) as [z0, z1] with [hle, h1]
        · exact mul_eq_zero_of_right z0
        · have h11 : _ ⊢[PRAAx] eqb (gcd v (S P)) one + eqb (rem v (S d)) zero ≐ two :=
            (congrAdd z1 h1).eqTrans (by dsimp only [one, two]; ipra_ring)
          have h21 : _ ⊢[PRAAx] le two one :=
            le_congr h11 (.eqRefl one) hle
          exact .botE _ (not_succ_le_self one _ h21)
      · exact mul_eq_zero_of_left (eqb_of_ne hnz)
    have hcmm := (coprimeMaskMul_at v (S d) (S P)).eqTrans hprod0
    apply ZT.derive
    rw [ZT.toZ_eq (signedDot_val (ZB.ofNat coprimeMaskMul) samples v (pairT (S d) (S P)) (S q₀)),
      ZT.toZ_mul, ZT.toZ_ofNat]
    have z0 : inst2 (zero : PTm 2) v (pairT (S d) (S P)) = zero := by simp [inst2]
    have hz_val : ZT.toZ Δ ((ZB.ofNat coprimeMaskMul).val v (pairT (S d) (S P))) = 0 := by
      show Groth.ι (Q.mk Δ (inst2 coprimeMaskMul v (pairT (S d) (S P)))) -
        Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) v (pairT (S d) (S P)))) = 0
      rw [z0, natEq hcmm]; ring
    rw [hz_val]; simp
  refine ZT.cancel_pos hK ?_
  apply ZT.derive
  rw [ZT.toZ_eq hmaster, ZT.toZ_mul, hrhs_zero, ZT.toZ_mul, ZT.toZ_ofNat]
  simp

/-- Full-period delta convolution: `∑_{u < P} [P ∣ u] · C_P(modSub P c u) = C_P(c)`. -/
theorem full_period_conv {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (cyclicConv (ZB.ofNat mulMask) samples P c P P) (signed P c) := by
  have hp_pos := Common.pos_of_one_le hp
  apply ZT.derive
  unfold cyclicConv
  rw [ZB.toZ_sum_point _ (j := zero) (Order.zero_lt_of_eq_succ hp_pos)]
  · rw [ZT.toZ_eq (cyclicConv_term (ZB.ofNat mulMask) samples P c P P zero),
      ZT.toZ_mul, samples_at]
    have hm0 : Γ ⊢[PRAAx] eqb (rem zero P) zero ≐ one := eqb_of_eq (rem_zero P)
    have hz_val : ZT.toZ Γ ((ZB.ofNat mulMask).val zero P) = 1 := by
      have z0 : inst2 (zero : PTm 2) zero P = zero := by simp [inst2]
      show Groth.ι (Q.mk Γ (inst2 mulMask zero P)) - Groth.ι (Q.mk Γ (inst2 (zero : PTm 2) zero P)) = 1
      rw [z0, mulMask_at, natEq hm0]; simp
    have hms0 : Γ ⊢[PRAAx] modSub P c zero ≐ rem c P := by
      unfold modSub
      have h1 : Γ ⊢[PRAAx] monus P (rem zero P) ≐ P :=
        (congrMonus (.eqRefl P) (rem_zero P)).eqTrans (monus_zero P)
      have h2 : Γ ⊢[PRAAx] c + monus P (rem zero P) ≐ P * one + c := by
        ipra_lc natEq h1
      exact (congrAp2 remF h2 (.eqRefl P)).eqTrans (rem_add_mul hp_pos one c)
    have hsc : Γ ⊢[PRAAx] ZT.eq (signed P (modSub P c zero)) (signed P c) :=
      ZT.derive ((ZT.toZ_eq (ZT.eq_of_parts
        (congrAp2 _ (.eqRefl _) (congrPairT (.eqRefl P) hms0))
        (congrAp2 _ (.eqRefl _) (congrPairT (.eqRefl P) hms0)))).trans
        (ZT.toZ_eq (signed_mod hp c)))
    rw [hz_val, ZT.toZ_eq hsc]; ring
  · ipra_enter [hu, hne] with [hp_pos] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    let Δ := LeanProofs.IPRA.neg (u ≐ zero) :: lt u (S P) :: Γ.map Fm.shift
    have hrem : Δ ⊢[PRAAx] rem u (S P) ≐ u := (Division.div_mod_of_lt hp_pos hu).andE₂
    have hne_rem : Δ ⊢[PRAAx] neg (rem u (S P) ≐ zero) :=
      .impI (hne.wk.impE (hrem.wk.eqSymm.eqTrans Prf.hyp0))
    have hm0 := eqb_of_ne hne_rem
    apply ZT.derive
    rw [ZT.toZ_eq (cyclicConv_term (ZB.ofNat mulMask) samples (S P) (S c) (S P) (S P) u),
      ZT.toZ_mul, ZT.toZ_ofNat]
    have z0 : inst2 (zero : PTm 2) u (S P) = zero := by simp [inst2]
    have hz_val : ZT.toZ Δ ((ZB.ofNat mulMask).val u (S P)) = 0 := by
      show Groth.ι (Q.mk Δ (inst2 mulMask u (S P))) - Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) u (S P))) = 0
      rw [z0, mulMask_at, natEq hm0]; ring
    rw [hz_val]; simp

/-- Hölder's formula for Ramanujan sums: with `q₀ = P / gcd(P, c)`,
`φ(q₀) · C_P(c) = φ(P) · C_{q₀}(1)` (and `C_{q₀}(1) = μ(q₀)` by `signed_one`). -/
theorem holder_formula {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (c : PTm n) :
    let q₀ := quo P (gcd P c)
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (phi q₀) * signed P c) (ZT.ofNat (phi P) * signed q₀ one) := by
  intro q₀_let
  dsimp only [q₀_let]
  have hp_pos := Common.pos_of_one_le hp
  have hg₀ := gcd_pos (B := c) hp_pos
  have eq₀ : Γ ⊢[PRAAx] P ≐ gcd P c * quo P (gcd P c) := eq_of_dvd' hg₀ (gcd_dvd_at hg₀).andE₁
  have hq₀_pos := pos_of_eq_mul hp_pos eq₀
  have hq₀ := Common.one_le_of_pos hq₀_pos
  have hdQP : Γ ⊢[PRAAx] dvd (quo P (gcd P c)) P := dvd_of_eq' hq₀_pos (eq₀.eqTrans (mul_comm _ _))
  have e1P : Γ ⊢[PRAAx] P ≐ one * P := (one_mul P).eqSymm
  have hmaster : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (phi (quo P (gcd P c)) * P) * cyclicConv (ZB.ofNat mulMask) samples P c P P)
      (ZT.ofNat P * (signedDot (ZB.ofNat coprimeMaskMul) samples).sum P (pairT (pairT one P) (quo P (gcd P c)))) :=
    shifted_multiple_conv hp_pos e1P c
  generalize quo P (gcd P c) = q₀ at eq₀ hq₀_pos hq₀ hdQP hmaster ⊢
  have hfull := full_period_conv hp c
  have hrhs : ZT.toZ Γ ((signedDot (ZB.ofNat coprimeMaskMul) samples).sum P (pairT (pairT one P) q₀)) =
      ZT.toZ Γ (signed q₀ one) * ZT.toZ Γ (ZT.ofNat (phi P)) := by
    have hphi_sum : ZT.toZ Γ (ZT.ofNat (phi P)) = ZT.toZ Γ ((ZB.ofNat totBody).sum P P) := by
      unfold phi
      rw [ZT.toZ_ofNat, ZB.toZ_sum_ofNat]
    rw [hphi_sum]
    refine ZB.toZ_sum_scale _ (ZB.ofNat totBody) (signed q₀ one) P (pairT (pairT one P) q₀) P ?_
    ipra_enter [_hv] with [hp_pos, hq₀_pos, hq₀, hdQP] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let v : PTm (n + 1) := var 0
    let Δ := lt v (S P) :: Γ.map Fm.shift
    apply ZT.derive
    rw [ZT.toZ_eq (signedDot_val (ZB.ofNat coprimeMaskMul) samples v (pairT one (S P)) (S q₀)),
      ZT.toZ_mul, samples_at, ZT.toZ_mul]
    have hm1 : Δ ⊢[PRAAx] eqb (rem v one) zero ≐ one := eqb_of_eq (Euler.rem_one v)
    have hcmm := (coprimeMaskMul_at v one (S P)).eqTrans
      ((congrMul hm1 (.eqRefl _)).eqTrans (one_mul _))
    have hc_toZ : ZT.toZ Δ ((ZB.ofNat coprimeMaskMul).val v (pairT one (S P))) =
        Groth.ι (Q.mk Δ (eqb (gcd v (S P)) one)) := by
      have z0 : inst2 (zero : PTm 2) v (pairT one (S P)) = zero := by simp [inst2]
      show Groth.ι (Q.mk Δ (inst2 coprimeMaskMul v (pairT one (S P)))) -
        Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) v (pairT one (S P)))) = _
      rw [z0, natEq hcmm]; simp
    have htot_toZ : ZT.toZ Δ ((ZB.ofNat totBody).val v (S P)) =
        Groth.ι (Q.mk Δ (eqb (gcd v (S P)) one)) := by
      have z0 : inst2 (zero : PTm 2) v (S P) = zero := by simp [inst2]
      show Groth.ι (Q.mk Δ (inst2 totBody v (S P))) -
        Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) v (S P))) = _
      rw [z0, inst2_tot]; simp
    rw [hc_toZ, htot_toZ]
    have h_case : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (eqb (gcd v (S P)) one) * signed (S q₀) v)
        (signed (S q₀) one * ZT.ofNat (eqb (gcd v (S P)) one)) := by
      ipra_cases (eq_or_ne (gcd v (S P)) one) as [hcop, hncop] with [hp_pos, hq₀_pos, hq₀, hdQP]
      · let Δ_cop := (gcd v (S P) ≐ one) :: Δ
        have hQv := coprime_dvd_left hq₀_pos hdQP (gcd_comm_one hp_pos hcop)
        have hunit : Δ_cop ⊢[PRAAx] ZT.eq (signed (S q₀) v) (signed (S q₀) one) := by
          have h1 := signed_unit (P := S q₀) (a := v) one hq₀ hQv
          have h2 := signed_mod hq₀ (v * one)
          have h3 : Δ_cop ⊢[PRAAx] ZT.eq (signed (S q₀) (v * one)) (signed (S q₀) v) :=
            ZT.eq_of_parts
              (congrAp2 _ (.eqRefl _) (congrPairT (.eqRefl (S q₀)) (Common.mul_one_right v)))
              (congrAp2 _ (.eqRefl _) (congrPairT (.eqRefl (S q₀)) (Common.mul_one_right v)))
          exact ZT.derive ((ZT.toZ_eq h3).symm.trans ((ZT.toZ_eq h2).symm.trans (ZT.toZ_eq h1)))
        apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq (eqb_of_eq hcop), ZT.toZ_eq hunit]; ring
      · apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq (eqb_of_ne hncop)]; simp
    have hcz := ZT.toZ_eq h_case
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at hcz
    exact hcz
  refine ZT.cancel_pos hp_pos ?_
  apply ZT.derive
  have hlhs_p : ZT.toZ Γ (ZT.ofNat P * (ZT.ofNat (phi q₀) * signed P c)) =
      ZT.toZ Γ (ZT.ofNat (phi q₀ * P) * cyclicConv (ZB.ofNat mulMask) samples P c P P) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, ZT.toZ_eq hfull]
    ring
  rw [hlhs_p, ZT.toZ_eq hmaster, ZT.toZ_mul, hrhs]
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ring

/-- `(u, d₁, ⟨P, c⟩) ↦ weight true s₁ P d₁ * [(P / d₁) ∣ u] * part s₂ P (modSub P c u)`. -/
private def idemTerm (s₁ s₂ : Bool) : PTm 3 :=
  weight true s₁ (fstT (var 2)) (var 1) *
    eqb (rem (var 0) (quo (fstT (var 2)) (var 1))) zero *
    part s₂ (fstT (var 2)) (modSub (fstT (var 2)) (sndT (var 2)) (var 0))

private def idemZB3 : ZB3 :=
  ⟨idemTerm true true + idemTerm false false,
   idemTerm true false + idemTerm false true⟩

private theorem idemTerm_at (s₁ s₂ : Bool) (u d₁ P c : PTm n) :
    Γ ⊢[PRAAx] inst3 (idemTerm s₁ s₂) u d₁ (pairT P c) ≐
      weight true s₁ P d₁ * eqb (rem u (quo P d₁)) zero * part s₂ P (modSub P c u) := by
  change Γ ⊢[PRAAx] Syn.subst ![u, d₁, pairT P c] (idemTerm s₁ s₂) ≐ _
  simp only [idemTerm, PTm.subst_mul, subst_weight, subst_eqb, subst_rem, subst_quo,
    subst_part, subst_modSub, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, PTm.subst_zero]
  have hP := fst_pair (Γ := Γ) P c
  have hc := snd_pair (Γ := Γ) P c
  have hw : Γ ⊢[PRAAx] weight true s₁ (fstT (pairT P c)) d₁ ≐ weight true s₁ P d₁ := by
    dsimp only [weight, if_true]
    unfold coefficient
    have hi : Γ ⊢[PRAAx] inst2 (mobius s₁) d₁ (succ (fstT (pairT P c))) ≐ inst2 (mobius s₁) d₁ (succ P) :=
      congrInst2 (mobius s₁) (.eqRefl d₁) (congrSucc hP)
    exact congrMul (congrMul (congrMul (.eqRefl _)
      (Common.congrEqb (congrAp2 remF hP (.eqRefl d₁)) (.eqRefl zero))) hi)
      (congrAp2 quoF hP (.eqRefl d₁))
  have hm : Γ ⊢[PRAAx] eqb (rem u (quo (fstT (pairT P c)) d₁)) zero ≐
      eqb (rem u (quo P d₁)) zero :=
    Common.congrEqb (congrAp2 remF (.eqRefl u) (congrAp2 quoF hP (.eqRefl d₁))) (.eqRefl zero)
  have hms : Γ ⊢[PRAAx] modSub (fstT (pairT P c)) (sndT (pairT P c)) u ≐ modSub P c u :=
    congrAp2 remF (congrAdd hc (congrMonus hP (congrAp2 remF (.eqRefl u) hP))) hP
  have hp : Γ ⊢[PRAAx] part s₂ (fstT (pairT P c)) (modSub (fstT (pairT P c)) (sndT (pairT P c)) u) ≐
      part s₂ P (modSub P c u) := by
    unfold part
    exact congrAp2 _ (congrSucc hP) (congrPairT hP hms)
  exact congrMul (congrMul hw hm) hp

private theorem idemZB3_val (u d₁ P c : PTm n) :
    ZT.toZ Γ (idemZB3.val u d₁ (pairT P c)) =
      (Groth.ι (Q.mk Γ (weight true true P d₁)) -
        Groth.ι (Q.mk Γ (weight true false P d₁))) *
      Groth.ι (Q.mk Γ (eqb (rem u (quo P d₁)) zero)) *
      ZT.toZ Γ (signed P (modSub P c u)) := by
  have e_add : ∀ a b : PTm 3, inst3 (a + b) u d₁ (pairT P c) =
      inst3 a u d₁ (pairT P c) + inst3 b u d₁ (pairT P c) := by intros; simp [inst3]
  show Groth.ι (Q.mk Γ (inst3 (idemTerm true true + idemTerm false false) u d₁ (pairT P c))) -
      Groth.ι (Q.mk Γ (inst3 (idemTerm true false + idemTerm false true) u d₁ (pairT P c))) = _
  rw [e_add, e_add]
  simp only [Q.mk_add, map_add]
  rw [natEq (idemTerm_at true true u d₁ P c), natEq (idemTerm_at false false u d₁ P c),
    natEq (idemTerm_at true false u d₁ P c), natEq (idemTerm_at false true u d₁ P c)]
  simp only [ZT.toZ, signed, Q.mk_mul, map_mul]
  ring

/-- Cyclic projector idempotence: `((P E) * (P E))(c) = P · C_P(c)`. -/
theorem projector_idempotent {P : PTm n} (hp : Γ ⊢[PRAAx] le one P) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (cyclicConv samples samples P c P P) (ZT.ofNat P * signed P c) := by
  have hp_pos := Common.pos_of_one_le hp
  apply ZT.derive
  -- 1. Express `cyclicConv samples samples` as `idemZB3.rows.sum P`
  have h_rows : ZT.toZ Γ (cyclicConv samples samples P c P P) =
      ZT.toZ Γ (idemZB3.rows.sum P (pairT (succ P) (pairT P c))) := by
    unfold cyclicConv
    refine ZB.toZ_sum_congr _ _ _ _ P ?_
    ipra_enter [_hu] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    let Δ := lt u (S P) :: Γ.map Fm.shift
    apply ZT.derive
    rw [ZT.toZ_eq (cyclicConv_term samples samples (S P) (S c) (S P) (S P) u),
      samples_at, samples_at, ZT.toZ_mul,
      ZT.toZ_eq (ZB3.rows_val idemZB3 u (S P).succ (pairT (S P) (S c)))]
    let wZB : ZB := ⟨partBody true, partBody false⟩
    have hsc := ZB.toZ_sum_scale (Γ := Δ)
      idemZB3.rowBody wZB (signed (S P) (modSub (S P) (S c) u))
      (S P).succ (pairT u (pairT (S P) (S c))) (pairT (S P) u)
    rw [hsc ?_]
    · have hw_eq : ZT.toZ Δ (wZB.sum (S P).succ (pairT (S P) u)) = ZT.toZ Δ (signed (S P) u) := rfl
      rw [hw_eq]; ring
    · ipra_enter [_hd₁] using [ZB.subst_val, subst_modSub, subst_signed]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let d₁ : PTm (n + 2) := var 0
      let Δ₂ := lt d₁ (S2 (S P)).succ :: Δ.map Fm.shift
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.rowBody_val idemZB3 (S2 u) d₁ (pairT (S2 (S P)) (S2 (S c)))),
        idemZB3_val, ZT.toZ_mul]
      have hw_val : ZT.toZ Δ₂ (wZB.val d₁ (pairT (S2 (S P)) (S2 u))) =
          (Groth.ι (Q.mk Δ₂ (weight true true (S2 (S P)) d₁)) -
            Groth.ι (Q.mk Δ₂ (weight true false (S2 (S P)) d₁))) *
          Groth.ι (Q.mk Δ₂ (eqb (rem (S2 u) (quo (S2 (S P)) d₁)) zero)) := by
        rw [ZB.toZ_val]
        simp only [wZB, weight, ite_true]
        rw [natEq (part_at true (S2 (S P)) (S2 u) d₁), natEq (part_at false (S2 (S P)) (S2 u) d₁)]
        dsimp only [contribution, amount]
        simp only [Q.mk_mul, map_mul]; dsimp only [one, rem, quo] at *; ring
      dsimp only [S2, d₁, Δ₂, one, rem, quo] at hw_val ⊢
      rw [hw_val]; ring
  -- 2. Apply Fubini and collapse `idemZB3.cols.sum (succ P)` at `d₁ = one < succ P`
  rw [h_rows, ZB3.toZ_fubini idemZB3 P (succ P) (pairT P c)]
  have h1_lt : Γ ⊢[PRAAx] lt one (succ P) := Order.succ_le_succ hp
  rw [ZB.toZ_sum_point idemZB3.cols h1_lt]
  · rw [ZT.toZ_eq (ZB3.cols_val idemZB3 one P (pairT P c))]
    let w1Z : ZT n := ⟨weight true true P one, weight true false P one⟩
    have hsc := ZB.toZ_sum_scale (Γ := Γ) idemZB3.colBody
      (signedDot (ZB.ofNat mulMask) (shiftRevZB samples)) w1Z P
      (pairT one (pairT P c)) (pairT P (pairT (pairT P c) P))
    rw [hsc ?_]
    · have hquo1 : Γ ⊢[PRAAx] quo P one ≐ P :=
        Totient.quo_eq (Common.succ_pos zero) (q := P) (r := zero)
          ((add_zero (one * P)).eqTrans (one_mul P)).eqSymm
          (Order.zero_lt_of_eq_succ (Common.succ_pos zero))
      have hrem1 : Γ ⊢[PRAAx] eqb (rem P one) zero ≐ one := eqb_of_eq (Euler.rem_one P)
      have hsg1 : Γ ⊢[PRAAx] sg one ≐ one := sg_succ zero
      have hs0 : Γ ⊢[PRAAx] eqb (AnalyticNumberTheory.Mobius.sq (succ one) (one : PTm n)) zero ≐ one :=
        eqb_of_eq AnalyticNumberTheory.Mobius.sq_two_one
      have ho0 : Γ ⊢[PRAAx] rem (AnalyticNumberTheory.Mobius.om (succ one) (one : PTm n)) two ≐ zero :=
        (congrAp2 remF AnalyticNumberTheory.Mobius.om_two_one (.eqRefl two)).eqTrans (rem_zero two)
      have hmp1 : Γ ⊢[PRAAx] muP (succ one) (one : PTm n) ≐ one :=
        (congrMul hs0 (eqb_of_eq ho0)).eqTrans (one_mul one)
      have hmn1 : Γ ⊢[PRAAx] muN (succ one) (one : PTm n) ≐ zero :=
        (congrMul hs0 (eqb_of_ne (.impI (succ_ne_zero (Prf.hyp0.eqSymm.eqTrans ho0.wk))))).eqTrans
          (mul_zero one)
      have hb1 := mu_bound (Common.succ_pos zero) (Order.succ_le_succ hp)
      have hmuP1 : Γ ⊢[PRAAx] muP (succ P) one ≐ one := hb1.andE₁.eqTrans hmp1
      have hmuN1 : Γ ⊢[PRAAx] muN (succ P) one ≐ zero := hb1.andE₂.eqTrans hmn1
      have hwt : Γ ⊢[PRAAx] weight true true P one ≐ P := by
        dsimp only [weight, if_true]
        unfold coefficient
        have hi : inst2 (mobius true) one (succ P) = muP (succ P) one := by
          simp [mobius, positiveMobius, inst2]
        rw [hi]
        exact (congrMul (congrMul (congrMul hsg1 hrem1) hmuP1) hquo1).eqTrans (by ipra_ring)
      have hwf : Γ ⊢[PRAAx] weight true false P one ≐ zero := by
        dsimp only [weight, if_true]
        unfold coefficient
        have hi : inst2 (mobius false) one (succ P) = muN (succ P) one := by
          simp [mobius, negativeMobius, inst2]
        rw [hi]
        exact mul_eq_zero_of_left (mul_eq_zero_of_right hmuN1)
      have hw1_toZ : ZT.toZ Γ w1Z = ZT.toZ Γ (ZT.ofNat P) := by
        simp only [w1Z, ZT.toZ, ZT.ofNat]
        rw [natEq hwt, natEq hwf]
      have hconv_eq : ZT.toZ Γ ((signedDot (ZB.ofNat mulMask) (shiftRevZB samples)).sum P
          (pairT P (pairT (pairT P c) P))) = ZT.toZ Γ (signed P c) :=
        ZT.toZ_eq (full_period_conv hp c)
      rw [hw1_toZ, hconv_eq, ZT.toZ_mul]
    · ipra_enter [_hu] using [ZB.subst_val]
      let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
      let u : PTm (n + 1) := var 0
      let Δ := lt u (S P) :: Γ.map Fm.shift
      have hquo1 : Δ ⊢[PRAAx] quo (S P) one ≐ S P :=
        Totient.quo_eq (Common.succ_pos zero) (q := S P) (r := zero)
          ((add_zero (one * S P)).eqTrans (one_mul (S P))).eqSymm
          (Order.zero_lt_of_eq_succ (Common.succ_pos zero))
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.colBody_val idemZB3 u one (pairT (S P) (S c))),
        idemZB3_val, ZT.toZ_mul,
        ZT.toZ_eq (cyclicConv_term (ZB.ofNat mulMask) samples (S P) (S c) (S P) (S P) u),
        ZT.toZ_mul, samples_at]
      have hm_eq : ZT.toZ Δ ((ZB.ofNat mulMask).val u (S P)) =
          Groth.ι (Q.mk Δ (eqb (rem u (quo (S P) one)) zero)) := by
        have z0 : inst2 (zero : PTm 2) u (S P) = zero := by simp [inst2]
        show Groth.ι (Q.mk Δ (inst2 mulMask u (S P))) - Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) u (S P))) = _
        rw [z0, mulMask_at, natEq (Common.congrEqb (congrAp2 remF (.eqRefl u) hquo1.eqSymm) (.eqRefl zero))]
        simp
      have hw_sub : ZT.toZ Δ (w1Z.subst (fun i => var i.succ)) =
          Groth.ι (Q.mk Δ (weight true true (S P) one)) -
            Groth.ι (Q.mk Δ (weight true false (S P) one)) := by
        simp [w1Z, S, ZT.subst, ZT.toZ, subst_weight, one]
      rw [hm_eq, hw_sub]; dsimp only [one, rem, quo] at *; ring
  · ipra_enter [_hd₁, hne1] with [hp_pos] using [ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let d₁ : PTm (n + 1) := var 0
    let Δ := LeanProofs.IPRA.neg (d₁ ≐ one) :: lt d₁ (S P).succ :: Γ.map Fm.shift
    apply ZT.derive
    rw [ZT.toZ_eq (ZB3.cols_val (Γ := Δ) idemZB3 d₁ (S P) (pairT (S P) (S c)))]
    let wdZ : ZT (n + 1) := ⟨weight true true (S P) d₁, weight true false (S P) d₁⟩
    have hsc := ZB.toZ_sum_scale (Γ := Δ) idemZB3.colBody
      (signedDot (ZB.ofNat mulMask) (shiftRevZB samples)) wdZ (S P)
      (pairT d₁ (pairT (S P) (S c))) (pairT (quo (S P) d₁) (pairT (pairT (S P) (S c)) (S P)))
    rw [hsc ?_]
    · rw [← ZT.toZ_mul]
      apply ZT.toZ_eq
      change Δ ⊢[PRAAx] ZT.eq (wdZ * cyclicConv (ZB.ofNat mulMask) samples (S P) (S c) (quo (S P) d₁) (S P))
        (ZT.ofNat zero)
      ipra_cases (zero_or_succ d₁) as [zd₁, posd₁] with [hp_pos, hne1]
      · have zt : _ ⊢[PRAAx] weight true true (S P) d₁ ≐ zero :=
          mul_eq_zero_of_left (coefficient_zero_index true (S P) d₁ zd₁)
        have zf : _ ⊢[PRAAx] weight true false (S P) d₁ ≐ zero :=
          mul_eq_zero_of_left (coefficient_zero_index false (S P) d₁ zd₁)
        apply ZT.derive
        rw [ZT.toZ_mul, ZT.toZ_ofNat]
        simp only [wdZ, ZT.toZ]
        rw [natEq zt, natEq zf]; simp
      · ipra_cases (eq_or_ne (rem (S P) d₁) zero) as [dvd1, ndvd1] with [hp_pos, hne1, posd₁]
        · have hd2 := AnalyticNumberTheory.CoprimeModulus.two_le_of_ne (Common.one_le_of_pos posd₁) hne1
          have eP1 := eq_of_dvd' posd₁ dvd1
          have hann := subgroup_annihilate hp_pos eP1 hd2 (S c)
          apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_eq hann, ZT.toZ_ofNat]; simp
        · have zt : _ ⊢[PRAAx] weight true true (S P) d₁ ≐ zero :=
            mul_eq_zero_of_left (coefficient_nondivisor true (S P) d₁ ndvd1)
          have zf : _ ⊢[PRAAx] weight true false (S P) d₁ ≐ zero :=
            mul_eq_zero_of_left (coefficient_nondivisor false (S P) d₁ ndvd1)
          apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_ofNat]
          simp only [wdZ, ZT.toZ]
          rw [natEq zt, natEq zf]; simp
    · ipra_enter [_hu] using [ZB.subst_val, subst_quo]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let u : PTm (n + 2) := var 0
      let Δ₂ := lt u (S2 (S P)) :: Δ.map Fm.shift
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.colBody_val idemZB3 u (S2 d₁) (pairT (S2 (S P)) (S2 (S c)))),
        idemZB3_val, ZT.toZ_mul,
        ZT.toZ_eq (cyclicConv_term (ZB.ofNat mulMask) samples (S2 (S P)) (S2 (S c))
          (quo (S2 (S P)) (S2 d₁)) (S2 (S P)) u),
        ZT.toZ_mul, samples_at]
      have hm_eq : ZT.toZ Δ₂ ((ZB.ofNat mulMask).val u (quo (S2 (S P)) (S2 d₁))) =
          Groth.ι (Q.mk Δ₂ (eqb (rem u (quo (S2 (S P)) (S2 d₁))) zero)) := by
        have z0 : inst2 (zero : PTm 2) u (quo (S2 (S P)) (S2 d₁)) = zero := by simp [inst2]
        show Groth.ι (Q.mk Δ₂ (inst2 mulMask u (quo (S2 (S P)) (S2 d₁)))) -
          Groth.ι (Q.mk Δ₂ (inst2 (zero : PTm 2) u (quo (S2 (S P)) (S2 d₁)))) = _
        rw [z0, mulMask_at]; simp
      have hw_sub : ZT.toZ Δ₂ (wdZ.subst (fun i => var i.succ)) =
          Groth.ι (Q.mk Δ₂ (weight true true (S2 (S P)) (S2 d₁))) -
            Groth.ι (Q.mk Δ₂ (weight true false (S2 (S P)) (S2 d₁))) := by
        simp [wdZ, S2, ZT.subst, ZT.toZ, subst_weight]
      rw [hm_eq, hw_sub]; dsimp only [one, rem, quo] at *; ring

/-! ## Gcd-fiber convolution and unit-invariant rational scalar readout -/

/-- Indicator `(u, ⟨P, g⟩) ↦ [gcd(u, P) = g]`. -/
def gcdEqMask : PTm 2 := eqb (gcd (var 0) (fstT (var 1))) (sndT (var 1))

theorem gcdEqMask_at (u P g : PTm n) :
    Γ ⊢[PRAAx] inst2 gcdEqMask u (pairT P g) ≐ eqb (gcd u P) g := by
  ipra_eval [gcdEqMask, subst_gcd]

/-- `(u, e, ⟨⟨g, M⟩, ⟨P, c⟩⟩) ↦ coefficient (mobius s₁) M e * ([g ∣ u] · [e ∣ u/g]) * part s₂ P (modSub P c u)`. -/
private def fiberTerm (s₁ s₂ : Bool) : PTm 3 :=
  coefficient (mobius s₁) (sndT (fstT (var 2))) (var 1) *
    (eqb (rem (var 0) (fstT (fstT (var 2)))) zero *
      eqb (rem (quo (var 0) (fstT (fstT (var 2)))) (var 1)) zero) *
    part s₂ (fstT (sndT (var 2))) (modSub (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0))

private def fiberZB3 : ZB3 :=
  ⟨fiberTerm true true + fiberTerm false false,
   fiberTerm true false + fiberTerm false true⟩

private theorem fiberTerm_at (s₁ s₂ : Bool) (u e g M P c : PTm n) :
    Γ ⊢[PRAAx] inst3 (fiberTerm s₁ s₂) u e (pairT (pairT g M) (pairT P c)) ≐
      coefficient (mobius s₁) M e *
        (eqb (rem u g) zero * eqb (rem (quo u g) e) zero) *
        part s₂ P (modSub P c u) := by
  let z := pairT (pairT g M) (pairT P c)
  change Γ ⊢[PRAAx] Syn.subst ![u, e, z] (fiberTerm s₁ s₂) ≐ _
  simp only [fiberTerm, PTm.subst_mul, subst_coefficient, subst_eqb, subst_rem, subst_quo,
    subst_part, subst_modSub, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, PTm.subst_zero]
  have hg : Γ ⊢[PRAAx] fstT (fstT z) ≐ g := (congrFst (fst_pair _ _)).eqTrans (fst_pair g M)
  have hM : Γ ⊢[PRAAx] sndT (fstT z) ≐ M := (congrSnd (fst_pair _ _)).eqTrans (snd_pair g M)
  have hP : Γ ⊢[PRAAx] fstT (sndT z) ≐ P := (congrFst (snd_pair _ _)).eqTrans (fst_pair P c)
  have hc : Γ ⊢[PRAAx] sndT (sndT z) ≐ c := (congrSnd (snd_pair _ _)).eqTrans (snd_pair P c)
  have hcf : Γ ⊢[PRAAx] coefficient (mobius s₁) (sndT (fstT z)) e ≐ coefficient (mobius s₁) M e := by
    unfold coefficient
    have hi : Γ ⊢[PRAAx] inst2 (mobius s₁) e (succ (sndT (fstT z))) ≐ inst2 (mobius s₁) e (succ M) :=
      congrInst2 (mobius s₁) (.eqRefl e) (congrSucc hM)
    exact congrMul (congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF hM (.eqRefl e)) (.eqRefl zero))) hi
  have hm1 : Γ ⊢[PRAAx] eqb (rem u (fstT (fstT z))) zero ≐ eqb (rem u g) zero :=
    Common.congrEqb (congrAp2 remF (.eqRefl u) hg) (.eqRefl zero)
  have hm2 : Γ ⊢[PRAAx] eqb (rem (quo u (fstT (fstT z))) e) zero ≐
      eqb (rem (quo u g) e) zero :=
    Common.congrEqb (congrAp2 remF (congrAp2 quoF (.eqRefl u) hg) (.eqRefl e)) (.eqRefl zero)
  have hms : Γ ⊢[PRAAx] modSub (fstT (sndT z)) (sndT (sndT z)) u ≐ modSub P c u :=
    congrAp2 remF (congrAdd hc (congrMonus hP (congrAp2 remF (.eqRefl u) hP))) hP
  have hp : Γ ⊢[PRAAx] part s₂ (fstT (sndT z)) (modSub (fstT (sndT z)) (sndT (sndT z)) u) ≐
      part s₂ P (modSub P c u) := by
    unfold part
    exact congrAp2 _ (congrSucc hP) (congrPairT hP hms)
  exact congrMul (congrMul hcf (congrMul hm1 hm2)) hp

private theorem fiberZB3_val (u e g M P c : PTm n) :
    ZT.toZ Γ (fiberZB3.val u e (pairT (pairT g M) (pairT P c))) =
      (Groth.ι (Q.mk Γ (coefficient (mobius true) M e)) -
        Groth.ι (Q.mk Γ (coefficient (mobius false) M e))) *
      Groth.ι (Q.mk Γ (eqb (rem u g) zero * eqb (rem (quo u g) e) zero)) *
      ZT.toZ Γ (signed P (modSub P c u)) := by
  let z := pairT (pairT g M) (pairT P c)
  have e_add : ∀ a b : PTm 3, inst3 (a + b) u e z = inst3 a u e z + inst3 b u e z := by
    intros; simp [inst3]
  show Groth.ι (Q.mk Γ (inst3 (fiberTerm true true + fiberTerm false false) u e z)) -
      Groth.ι (Q.mk Γ (inst3 (fiberTerm true false + fiberTerm false true) u e z)) = _
  rw [e_add, e_add]
  simp only [Q.mk_add, map_add]
  rw [natEq (fiberTerm_at true true u e g M P c), natEq (fiberTerm_at false false u e g M P c),
    natEq (fiberTerm_at true false u e g M P c), natEq (fiberTerm_at false true u e g M P c)]
  simp only [ZT.toZ, signed, Q.mk_mul, map_mul]
  ring

private theorem dvd_step_prod {g e u : PTm n}
    (hg : Γ ⊢[PRAAx] g ≐ succ (pred g)) (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    Γ ⊢[PRAAx] eqb (rem u g) zero * eqb (rem (quo u g) e) zero ≐ eqb (rem u (g * e)) zero := by
  ipra_cases (eq_or_ne (rem u g) zero) as [hdu, hndu] with [hg, he]
  · let Δ₁ := (rem u g ≐ zero) :: Γ
    have eu := eq_of_dvd' hg hdu
    have hiff : Δ₁ ⊢[PRAAx] eqb (rem (quo u g) e) zero ≐ eqb (rem u (g * e)) zero :=
      GcdFiber.eqb_iff
        (.impI (dvd_congr eu.wk.eqSymm (GcdFiber.dvd_mul_both hg.wk he.wk Prf.hyp0)))
        (.impI (GcdFiber.dvd_cancel hg.wk he.wk (dvd_congr eu.wk Prf.hyp0)))
    exact (congrMul (eqb_of_eq hdu) hiff).eqTrans (one_mul _)
  · let Δ₂ := neg (rem u g ≐ zero) :: Γ
    have hnd_ge : Δ₂ ⊢[PRAAx] neg (rem u (g * e) ≐ zero) := by
      refine .impI ?_
      have dg : ((rem u (g * e) ≐ zero) :: Δ₂) ⊢[PRAAx] dvd g (g * e) :=
        dvd_of_eq' hg.wk (w := e) (.eqRefl _)
      exact hndu.wk.impE (dvd_trans' hg.wk (pos_mul hg.wk he.wk) dg Prf.hyp0)
    exact (mul_eq_zero_of_left (eqb_of_ne hndu)).eqTrans (eqb_of_ne hnd_ge).eqSymm

/-- Gcd-fiber convolution identity: for `P ≐ g * M`,
`∑_{u < P} [gcd(u, P) = g] · C_P(modSub P c u) = C_M(1) · C_P(c)`. -/
theorem gcd_fiber_conv {P g M : PTm n}
    (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (eg : Γ ⊢[PRAAx] P ≐ g * M) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (cyclicConv (ZB.ofNat gcdEqMask) samples P c (pairT P g) P)
      (signed M one * signed P c) := by
  have hg := pos_of_eq_mul hp (eg.eqTrans (mul_comm _ _))
  have hM := pos_of_eq_mul hp eg
  let z3 := pairT (pairT g M) (pairT P c)
  apply ZT.derive
  -- 1. Match `cyclicConv (ZB.ofNat gcdEqMask) samples` with `fiberZB3.rows.sum P`
  have h_rows : ZT.toZ Γ (cyclicConv (ZB.ofNat gcdEqMask) samples P c (pairT P g) P) =
      ZT.toZ Γ (fiberZB3.rows.sum P (pairT (succ M) z3)) := by
    unfold cyclicConv
    refine ZB.toZ_sum_congr _ _ _ _ P ?_
    ipra_enter [_hu] with [hg, hM, eg] using [z3, ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    let Δ := lt u (S P) :: Γ.map Fm.shift
    let z3s := pairT (pairT (S g) (S M)) (pairT (S P) (S c))
    apply ZT.derive
    rw [ZT.toZ_eq (cyclicConv_term (ZB.ofNat gcdEqMask) samples (S P) (S c) (pairT (S P) (S g)) (S P) u),
      ZT.toZ_mul, samples_at,
      ZT.toZ_eq (ZB3.rows_val fiberZB3 u (S M).succ z3s)]
    let divZB : ZB := ⟨divisorBody positiveMobius, divisorBody negativeMobius⟩
    have hsc := ZB.toZ_sum_scale (Γ := Δ)
      fiberZB3.rowBody divZB
      (ZT.ofNat (eqb (rem u (S g)) zero) * signed (S P) (modSub (S P) (S c) u))
      (S M).succ (pairT u z3s) (pairT (S M) (quo u (S g)))
    rw [hsc ?_]
    · have hres := CoprimeMask.residue (quo u (S g)) (Common.one_le_of_pos hM)
      have hdiv_toZ : ZT.toZ Δ (divZB.sum (S M).succ (pairT (S M) (quo u (S g)))) =
          Groth.ι (Q.mk Δ (eqb (gcd (quo u (S g)) (S M)) one)) := by
        have h' := natEq hres
        simp only [Q.mk_add, map_add] at h'
        rw [ZB.toZ_sum]; dsimp only [divZB]; linear_combination h'
      have hfp : Δ ⊢[PRAAx] eqb (gcd u (S P)) (S g) ≐
          eqb (rem u (S g)) zero * eqb (gcd (quo u (S g)) (S M)) one :=
        (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl u) eg) (.eqRefl (S g))).eqTrans
          (GcdFiber.fiber_point hg hM u)
      have hgm_toZ : ZT.toZ Δ ((ZB.ofNat gcdEqMask).val u (pairT (S P) (S g))) =
          Groth.ι (Q.mk Δ (eqb (rem u (S g)) zero)) *
            Groth.ι (Q.mk Δ (eqb (gcd (quo u (S g)) (S M)) one)) := by
        have z0 : inst2 (zero : PTm 2) u (pairT (S P) (S g)) = zero := by simp [inst2]
        show Groth.ι (Q.mk Δ (inst2 gcdEqMask u (pairT (S P) (S g)))) -
          Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) u (pairT (S P) (S g)))) = _
        rw [z0, natEq ((gcdEqMask_at u (S P) (S g)).eqTrans hfp)]
        simp only [Q.mk_mul, map_mul, Q.mk_zero, map_zero]; ring
      rw [hdiv_toZ, hgm_toZ, ZT.toZ_mul, ZT.toZ_ofNat]
      dsimp only [one, rem, quo] at *; ring
    · ipra_enter [_he] using [z3s, ZB.subst_val, subst_quo, subst_modSub, subst_rem]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let e : PTm (n + 2) := var 0
      let Δ₂ := lt e (S2 (S M)).succ :: Δ.map Fm.shift
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.rowBody_val fiberZB3 (S2 u) e
        (pairT (pairT (S2 (S g)) (S2 (S M))) (pairT (S2 (S P)) (S2 (S c))))),
        fiberZB3_val]
      have hdiv_val : ZT.toZ Δ₂ (divZB.val e (pairT (S2 (S M)) (quo (S2 u) (S2 (S g))))) =
          (Groth.ι (Q.mk Δ₂ (coefficient (mobius true) (S2 (S M)) e)) -
            Groth.ι (Q.mk Δ₂ (coefficient (mobius false) (S2 (S M)) e))) *
          Groth.ι (Q.mk Δ₂ (eqb (rem (quo (S2 u) (S2 (S g))) e) zero)) := by
        rw [ZB.toZ_val]
        simp only [divZB, mobius, ite_true, Bool.false_eq_true, ite_false]
        rw [natEq (divisor_at positiveMobius (S2 (S M)) (quo (S2 u) (S2 (S g))) e),
          natEq (divisor_at negativeMobius (S2 (S M)) (quo (S2 u) (S2 (S g))) e)]
        simp only [Q.mk_mul, map_mul]; ring
      dsimp only [S2, e, Δ₂, one, rem, quo] at hdiv_val ⊢
      rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, hdiv_val]
      simp only [Q.mk_mul, map_mul]; ring
  -- 2. Apply Fubini and collapse `fiberZB3.cols.sum (succ M)` at `e = M < succ M`
  rw [h_rows, ZB3.toZ_fubini fiberZB3 P (succ M) z3]
  rw [ZB.toZ_sum_point fiberZB3.cols (j := M) (Order.lt_succ_of_le (le_refl M))]
  · rw [ZT.toZ_eq (ZB3.cols_val fiberZB3 M P z3)]
    let cMZ : ZT n := ⟨coefficient (mobius true) M M, coefficient (mobius false) M M⟩
    have hsc := ZB.toZ_sum_scale (Γ := Γ) fiberZB3.colBody
      (signedDot (ZB.ofNat mulMask) (shiftRevZB samples)) cMZ P
      (pairT M z3) (pairT P (pairT (pairT P c) P))
    rw [hsc ?_]
    · have hsgM : Γ ⊢[PRAAx] sg M ≐ one := (Common.congrSg hM).eqTrans (sg_succ _)
      have hremM : Γ ⊢[PRAAx] eqb (rem M M) zero ≐ one := eqb_of_eq (dvd_self' hM)
      have hct : Γ ⊢[PRAAx] coefficient (mobius true) M M ≐ muP (succ M) M := by
        unfold coefficient
        have hi : inst2 (mobius true) M (succ M) = muP (succ M) M := by
          simp [mobius, positiveMobius, inst2]
        rw [hi]
        ipra_lc 𝔞 (eqb (rem M M) zero) * 𝔞 (muP (succ M) M) * natEq hsgM + 𝔞 (muP (succ M) M) * natEq hremM
      have hcf : Γ ⊢[PRAAx] coefficient (mobius false) M M ≐ muN (succ M) M := by
        unfold coefficient
        have hi : inst2 (mobius false) M (succ M) = muN (succ M) M := by
          simp [mobius, negativeMobius, inst2]
        rw [hi]
        ipra_lc 𝔞 (eqb (rem M M) zero) * 𝔞 (muN (succ M) M) * natEq hsgM + 𝔞 (muN (succ M) M) * natEq hremM
      have hcM_toZ : ZT.toZ Γ cMZ = ZT.toZ Γ (signed M one) := by
        rw [ZT.toZ_eq (signed_one (Common.one_le_of_pos hM))]
        simp only [cMZ, mobiusZ, ZT.toZ]
        rw [natEq hct, natEq hcf]
      have hfull_toZ : ZT.toZ Γ ((signedDot (ZB.ofNat mulMask) (shiftRevZB samples)).sum P
          (pairT P (pairT (pairT P c) P))) = ZT.toZ Γ (signed P c) :=
        ZT.toZ_eq (full_period_conv (Common.one_le_of_pos hp) c)
      rw [hcM_toZ, hfull_toZ, ZT.toZ_mul]
    · ipra_enter [_hu] with [hg, hM, eg] using [z3, ZB.subst_val]
      let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
      let u : PTm (n + 1) := var 0
      let Δ := lt u (S P) :: Γ.map Fm.shift
      have hdstep := (dvd_step_prod (u := u) hg hM).eqTrans
        (Common.congrEqb (congrAp2 remF (.eqRefl u) eg.eqSymm) (.eqRefl zero))
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.colBody_val fiberZB3 u (S M)
        (pairT (pairT (S g) (S M)) (pairT (S P) (S c)))),
        fiberZB3_val, ZT.toZ_mul,
        ZT.toZ_eq (cyclicConv_term (ZB.ofNat mulMask) samples (S P) (S c) (S P) (S P) u),
        ZT.toZ_mul, samples_at]
      have hm_eq : ZT.toZ Δ ((ZB.ofNat mulMask).val u (S P)) =
          Groth.ι (Q.mk Δ (eqb (rem u (S g)) zero * eqb (rem (quo u (S g)) (S M)) zero)) := by
        have z0 : inst2 (zero : PTm 2) u (S P) = zero := by simp [inst2]
        show Groth.ι (Q.mk Δ (inst2 mulMask u (S P))) - Groth.ι (Q.mk Δ (inst2 (zero : PTm 2) u (S P))) = _
        rw [z0, mulMask_at, natEq hdstep.eqSymm]; simp [Δ, u, S]
      have hc_sub : ZT.toZ Δ (cMZ.subst (fun i => var i.succ)) =
          Groth.ι (Q.mk Δ (coefficient (mobius true) (S M) (S M))) -
            Groth.ι (Q.mk Δ (coefficient (mobius false) (S M) (S M))) := by
        simp [cMZ, S, ZT.subst, ZT.toZ, subst_coefficient]
      rw [hm_eq, hc_sub]; simp only [Q.mk_mul, map_mul]; dsimp only [one, rem, quo] at *; ring
  · ipra_enter [he_lt, hneM] with [hp, hg, hM, eg] using [z3, ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let e : PTm (n + 1) := var 0
    let z3s := pairT (pairT (S g) (S M)) (pairT (S P) (S c))
    let Δ := LeanProofs.IPRA.neg (e ≐ S M) :: lt e (S M).succ :: Γ.map Fm.shift
    apply ZT.derive
    rw [ZT.toZ_eq (ZB3.cols_val (Γ := Δ) fiberZB3 e (S P) z3s)]
    have h_col0 : Δ ⊢[PRAAx] ZT.eq (fiberZB3.colBody.sum (S P) (pairT e z3s)) (ZT.ofNat zero) := by
      ipra_cases (zero_or_succ e) as [ze, pose] with [hp, hg, hM, eg, hneM]
      · apply ZT.derive
        rw [ZT.toZ_ofNat]; simp only [Q.mk_zero, map_zero]
        refine ZB.toZ_sum_zero_of_all _ (S P) _ ?_
        ipra_enter [_hu] with [ze] using [z3s, ZB.subst_val]
        let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
        let u : PTm (n + 2) := var 0
        have zt := coefficient_zero_index true (S2 (S M)) (S2 e) ze
        have zf := coefficient_zero_index false (S2 (S M)) (S2 e) ze
        apply ZT.derive
        rw [ZT.toZ_eq (ZB3.colBody_val fiberZB3 u (S2 e)
          (pairT (pairT (S2 (S g)) (S2 (S M))) (pairT (S2 (S P)) (S2 (S c))))),
          fiberZB3_val, natEq zt, natEq zf, ZT.toZ_ofNat]; simp
      · ipra_cases (eq_or_ne (rem (S M) e) zero) as [dvdM, ndvdM] with [hp, hg, hM, eg, hneM, pose]
        · let Δ_dvd := (rem (S M) e ≐ zero) :: (e ≐ (pred e).succ) :: Δ
          have eMe := eq_of_dvd' pose dvdM
          let d_e := quo (S M) e
          have hde_pos := pos_of_eq_mul hM eMe
          have hde_ne1 : Δ_dvd ⊢[PRAAx] neg (d_e ≐ one) := by
            refine .impI ?_
            have eeM := (eMe.wk.eqTrans ((congrMul (.eqRefl e) Prf.hyp0).eqTrans (Common.mul_one_right e))).eqSymm
            exact hneM.wk.impE eeM
          have hde2 := AnalyticNumberTheory.CoprimeModulus.two_le_of_ne (Common.one_le_of_pos hde_pos) hde_ne1
          have eP_ge : Δ_dvd ⊢[PRAAx] S P ≐ d_e * (S g * e) := by
            ipra_lc natEq eg + 𝔞 (S g) * natEq eMe
          have hann := subgroup_annihilate hp eP_ge hde2 (S c)
          unfold cyclicConv at hann
          let ceZ : ZT (n + 1) := ⟨coefficient (mobius true) (S M) e, coefficient (mobius false) (S M) e⟩
          apply ZT.derive
          have hsc := ZB.toZ_sum_scale (Γ := Δ_dvd) fiberZB3.colBody
            (signedDot (ZB.ofNat mulMask) (shiftRevZB samples)) ceZ (S P)
            (pairT e z3s) (pairT (S g * e) (pairT (pairT (S P) (S c)) (S P)))
          rw [hsc ?_, ZT.toZ_eq hann, ZT.toZ_ofNat]; · simp
          ipra_enter [_hu] with [hg, pose] using [z3s, ZB.subst_val]
          let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
          let u : PTm (n + 2) := var 0
          let e2 : PTm (n + 2) := var 1
          dsimp only [Δ_dvd, Δ, S, e, LeanProofs.IPRA.neg, rem] at hg pose ⊢
          simp only [List.map_cons, List.map_map, Fm.shift, Fm.subst_imp, Fm.subst_bot,
            Fm.subst_eq, subst_lt, subst_ap2, PTm.subst_pred, PTm.subst_zero,
            ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] at hg pose ⊢
          have hdstep := dvd_step_prod (u := u) hg pose
          apply ZT.derive
          rw [ZT.toZ_eq (ZB3.colBody_val fiberZB3 u e2
            (pairT (pairT (S2 (S g)) (S2 (S M))) (pairT (S2 (S P)) (S2 (S c))))),
            fiberZB3_val, ZT.toZ_mul,
            ZT.toZ_eq (cyclicConv_term (ZB.ofNat mulMask) samples (S2 (S P)) (S2 (S c))
              (S2 (S g) * e2) (S2 (S P)) u),
            ZT.toZ_mul, samples_at]
          have z0 : inst2 (zero : PTm 2) u (S2 (S g) * e2) = zero := by simp [inst2]
          have hc_eq : ceZ.subst (fun i => var i.succ) =
              ⟨coefficient (mobius true) (S2 (S M)) e2, coefficient (mobius false) (S2 (S M)) e2⟩ := by
            simp [ceZ, e2, S2, S, e, ZT.subst, subst_coefficient]
          dsimp only [ZB.val, ZB.ofNat]
          rw [z0, hc_eq, show (⟨inst2 mulMask u (S2 (S g) * e2), zero⟩ : ZT (n + 2)) =
              ZT.ofNat (inst2 mulMask u (S2 (S g) * e2)) from rfl,
            ZT.toZ_ofNat, mulMask_at u (S2 (S g) * e2), natEq hdstep.eqSymm]
          simp only [ZT.toZ, Q.mk_mul, map_mul]; dsimp only [one, rem, quo, S2, S, u, e2] at *; ring
        · apply ZT.derive
          rw [ZT.toZ_ofNat]; simp only [Q.mk_zero, map_zero]
          refine ZB.toZ_sum_zero_of_all _ (S P) _ ?_
          ipra_enter [_hu] with [ndvdM] using [z3s, ZB.subst_val]
          let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
          let u : PTm (n + 2) := var 0
          have zt := coefficient_nondivisor true (S2 (S M)) (S2 e) ndvdM
          have zf := coefficient_nondivisor false (S2 (S M)) (S2 e) ndvdM
          apply ZT.derive
          rw [ZT.toZ_eq (ZB3.colBody_val fiberZB3 u (S2 e)
            (pairT (pairT (S2 (S g)) (S2 (S M))) (pairT (S2 (S P)) (S2 (S c))))),
            fiberZB3_val, natEq zt, natEq zf, ZT.toZ_ofNat]; simp
    exact ZT.toZ_eq h_col0

/-- Object-language unit invariance of a signed body `Y(_, y)` modulo `P`:
`∀ a < P, ∀ w < P, gcd(w, P) = 1 → Y((w · a) mod P, y) = Y(a, y)`. -/
def unitInvariant (Y : ZB) (P y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift P) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift P)) ⟶
      gcd (var 0) (Syn.shift (Syn.shift P)) ≐ one ⟶
      ZT.eq (Y.val (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift P))) (Syn.shift (Syn.shift y)))
        (Y.val (Syn.shift (var 0)) (Syn.shift (Syn.shift y)))))

private theorem subst_unitInvariant {m : ℕ} (σ : Fin n → PTm m) (Y : ZB) (P y : PTm n) :
    (unitInvariant Y P y).subst σ = unitInvariant Y (Syn.subst σ P) (Syn.subst σ y) := by
  simp only [unitInvariant, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, ZT.subst_eq,
    ZB.subst_val, subst_rem, PTm.subst_mul, subst_gcd, Syn.subst_var,
    Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst, one, PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ]

/-- Every unit-invariant signed body `Y` modulo `P` depends only on `gcd(u, P) mod P`. -/
theorem unit_invariant_gcd_orbit (Y : ZB) {P y u : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (hinv : Γ ⊢[PRAAx] unitInvariant Y P y)
    (hu : Γ ⊢[PRAAx] lt u P) :
    Γ ⊢[PRAAx] ZT.eq (Y.val u y) (Y.val (rem (gcd u P) P) y) := by
  have hp_pos := Common.pos_of_one_le hp
  ipra_cases (zero_or_succ u) as [zu, posu] with [hp_pos, hinv, hu]
  · have hgP : ((u ≐ zero) :: Γ) ⊢[PRAAx] gcd u P ≐ P :=
      CoprimeMask.gcd_of_multiple hp_pos (dvd_of_eq' hp_pos (w := zero) (zu.eqTrans (mul_zero P).eqSymm))
    have hrem0 : ((u ≐ zero) :: Γ) ⊢[PRAAx] rem (gcd u P) P ≐ u :=
      (congrAp2 remF hgP (.eqRefl P)).eqTrans ((dvd_self' hp_pos).eqTrans zu.eqSymm)
    exact ZT.eq_of_parts
      (congrInst2 Y.pos hrem0.eqSymm (.eqRefl y))
      (congrInst2 Y.neg hrem0.eqSymm (.eqRefl y))
  · let Δ := (u ≐ (pred u).succ) :: Γ
    let g := gcd u P
    let M := quo P g
    let r := quo u g
    have hg : Δ ⊢[PRAAx] g ≐ succ (pred g) := AnalyticNumberTheory.Order.gcd_pos_right (a := u) hp_pos
    have gparts := gcd_dvd_at hg
    have hgu : Δ ⊢[PRAAx] le g u := dvd_le' hg gparts.andE₁ posu
    have hg_lt : Δ ⊢[PRAAx] lt g P := le_trans (Order.succ_le_succ hgu) hu
    have hrem_g : Δ ⊢[PRAAx] rem g P ≐ g := (Division.div_mod_of_lt hp_pos hg_lt).andE₂
    have eu : Δ ⊢[PRAAx] u ≐ g * r := eq_of_dvd' hg gparts.andE₁
    have eP : Δ ⊢[PRAAx] P ≐ g * M := eq_of_dvd' hg gparts.andE₂
    have hM : Δ ⊢[PRAAx] M ≐ succ (pred M) := pos_of_eq_mul hp_pos eP
    have hdMP : Δ ⊢[PRAAx] dvd M P := dvd_of_eq' hM (eP.eqTrans (mul_comm _ _))
    have hrM : Δ ⊢[PRAAx] lt r M := by
      ipra_cases (lt_or_le r M) as [hlt, hge] with [eu, eP, hu]
      · exact hlt
      · have hle_Pu : (le M r :: Δ) ⊢[PRAAx] le P u :=
          le_congr eP.eqSymm eu.eqSymm (Common.mul_le_mul (le_refl g) hge)
        exact .botE _ (not_succ_le_self u _ (le_trans hu hle_Pu))
    have hcop_rM : Δ ⊢[PRAAx] gcd r M ≐ one :=
      GcdFiber.fiber_fwd hg hM eu
        (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl u) eP.eqSymm)
    have hlift := lift_unit hM hp_pos hdMP hrM hcop_rM
    let w := liftUnit r M P
    have hw_lt := hlift.andE₁
    have hw_rem := hlift.andE₂.andE₁
    have hw_cop := hlift.andE₂.andE₂
    have hwg_eq : Δ ⊢[PRAAx] w * g ≐ P * quo w M + u := by
      have hdm_w := (dm hM w).andE₁
      ipra_lc 𝔞 g * natEq hdm_w + 𝔞 g * natEq hw_rem - 𝔞 (quo w M) * natEq eP - natEq eu
    have hrem_wg : Δ ⊢[PRAAx] rem (w * rem g P) P ≐ u :=
      (congrAp2 remF (congrMul (.eqRefl w) hrem_g) (.eqRefl P)).eqTrans
        ((congrAp2 remF hwg_eq (.eqRefl P)).eqTrans
          ((rem_add_mul hp_pos (quo w M) u).eqTrans (Division.div_mod_of_lt hp_pos hu).andE₂))
    have ha_lt : Δ ⊢[PRAAx] lt (rem g P) P := lt_congr hrem_g.eqSymm (.eqRefl P) hg_lt
    -- Instantiate `hinv` at `a = rem g P` and `v = w`
    have h1_raw := Prf.allE (rem g P) hinv
    have h1_eq : (lt (var 0) (Syn.shift P) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift P)) ⟶
          gcd (var 0) (Syn.shift (Syn.shift P)) ≐ one ⟶
          ZT.eq (Y.val (rem (var 0 * Syn.shift (var 0)) (Syn.shift (Syn.shift P))) (Syn.shift (Syn.shift y)))
            (Y.val (Syn.shift (var 0)) (Syn.shift (Syn.shift y))))).subst (Syn.inst (rem g P)) =
      (lt (rem g P) P ⟶
        Fm.all (lt (var 0) (Syn.shift P) ⟶
          gcd (var 0) (Syn.shift P) ≐ one ⟶
          ZT.eq (Y.val (rem (var 0 * Syn.shift (rem g P)) (Syn.shift P)) (Syn.shift y))
            (Y.val (Syn.shift (rem g P)) (Syn.shift y)))) := by
      simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, ZT.subst_eq, ZB.subst_val,
        subst_rem, PTm.subst_mul, subst_gcd]
      simp [Syn.shift, Syn.up, Syn.inst, Syn.subst_subst, one]
    have h2 : Δ ⊢[PRAAx]
        Fm.all (lt (var 0) (Syn.shift P) ⟶
          gcd (var 0) (Syn.shift P) ≐ one ⟶
          ZT.eq (Y.val (rem (var 0 * Syn.shift (rem g P)) (Syn.shift P)) (Syn.shift y))
            (Y.val (Syn.shift (rem g P)) (Syn.shift y))) :=
      (h1_eq ▸ h1_raw).impE ha_lt
    have h3_raw := Prf.allE w h2
    have h3_eq : (lt (var 0) (Syn.shift P) ⟶
        gcd (var 0) (Syn.shift P) ≐ one ⟶
        ZT.eq (Y.val (rem (var 0 * Syn.shift (rem g P)) (Syn.shift P)) (Syn.shift y))
          (Y.val (Syn.shift (rem g P)) (Syn.shift y))).subst (Syn.inst w) =
      (lt w P ⟶ gcd w P ≐ one ⟶
        ZT.eq (Y.val (rem (w * rem g P) P) y) (Y.val (rem g P) y)) := by
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, ZT.subst_eq, ZB.subst_val,
        subst_rem, PTm.subst_mul, subst_gcd, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, one, PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
    have h4 := ((h3_eq ▸ h3_raw).impE hw_lt).impE hw_cop
    have h5 : Δ ⊢[PRAAx] ZT.eq (Y.val u y) (Y.val (rem (w * rem g P) P) y) :=
      ZT.eq_of_parts
        (congrInst2 Y.pos hrem_wg.eqSymm (.eqRefl y))
        (congrInst2 Y.neg hrem_wg.eqSymm (.eqRefl y))
    exact ZT.derive ((ZT.toZ_eq h5).trans (ZT.toZ_eq h4))

private def divisorReadoutTerm (Y : ZB) : ZT 2 :=
  ZT.ofNat (sg (var 0) * eqb (rem (fstT (var 1)) (var 0)) zero) *
    Y.val (rem (var 0) (fstT (var 1))) (sndT (var 1)) *
    signed (quo (fstT (var 1)) (var 0)) one

/-- Divisor-weighted Möbius readout body:
`(g, ⟨P, y⟩) ↦ (sg g · [g ∣ P]) · Y(g mod P, y) · C_{P / g}(1)`. -/
def divisorReadoutBody (Y : ZB) : ZB :=
  ⟨(divisorReadoutTerm Y).pos, (divisorReadoutTerm Y).neg⟩

/-- The Möbius-weighted divisor readout `∑_{g ≤ P, g ∣ P} Y(g mod P, y) · C_{P / g}(1)`. -/
def divisorReadout (Y : ZB) (P y : PTm n) : ZT n :=
  (divisorReadoutBody Y).sum (succ P) (pairT P y)

private theorem subst_sg_local {m : ℕ} (σ : Fin 2 → PTm m) (t : PTm 2) :
    Syn.subst σ (sg t) = sg (Syn.subst σ t) := by
  simp [sg]

private theorem divisorReadoutBody_val (Y : ZB) (P y g : PTm n) :
    ZT.toZ Γ ((divisorReadoutBody Y).val g (pairT P y)) =
      Groth.ι (Q.mk Γ (sg g * eqb (rem P g) zero)) *
        ZT.toZ Γ (Y.val (rem g P) y) *
        ZT.toZ Γ (signed (quo P g) one) := by
  let z := pairT P y
  have hP := fst_pair (Γ := Γ) P y
  have hy := snd_pair (Γ := Γ) P y
  have hval_eq : (divisorReadoutBody Y).val g z =
      ZT.ofNat (sg g * eqb (rem (fstT z) g) zero) *
        Y.val (rem g (fstT z)) (sndT z) *
        signed (quo (fstT z) g) one := by
    change (divisorReadoutTerm Y).subst ![g, z] = _
    simp only [divisorReadoutTerm, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_signed,
      PTm.subst_mul, subst_sg_local, subst_eqb, subst_rem, subst_quo, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_zero,
      one, ConciseIPRA.PTm.subst_succ]
  rw [hval_eq, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat]
  have hm : Γ ⊢[PRAAx] sg g * eqb (rem (fstT z) g) zero ≐ sg g * eqb (rem P g) zero :=
    congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF hP (.eqRefl g)) (.eqRefl zero))
  have hy_eq : Γ ⊢[PRAAx] ZT.eq (Y.val (rem g (fstT z)) (sndT z)) (Y.val (rem g P) y) :=
    ZT.eq_of_parts
      (congrInst2 Y.pos (congrAp2 remF (.eqRefl g) hP) hy)
      (congrInst2 Y.neg (congrAp2 remF (.eqRefl g) hP) hy)
  have hs_eq : Γ ⊢[PRAAx] ZT.eq (signed (quo (fstT z) g) one) (signed (quo P g) one) :=
    ZT.eq_of_parts
      (congrAp2 _ (congrSucc (congrAp2 quoF hP (.eqRefl g))) (congrPairT (congrAp2 quoF hP (.eqRefl g)) (.eqRefl one)))
      (congrAp2 _ (congrSucc (congrAp2 quoF hP (.eqRefl g))) (congrPairT (congrAp2 quoF hP (.eqRefl g)) (.eqRefl one)))
  rw [natEq hm, ZT.toZ_eq hy_eq, ZT.toZ_eq hs_eq]

/-- `(u, g, ⟨⟨P, c⟩, y⟩) ↦ [gcd(u, P) = g] * Y_s₁(g mod P, y) * part s₂ P (modSub P c u)`. -/
private def readoutTerm (Y : ZB) (s₁ s₂ : Bool) : PTm 3 :=
  let P := fstT (fstT (var 2))
  let c := sndT (fstT (var 2))
  let y := sndT (var 2)
  eqb (gcd (var 0) P) (var 1) *
    inst2 (if s₁ then Y.pos else Y.neg) (rem (var 1) P) y *
    part s₂ P (modSub P c (var 0))

private def readoutZB3 (Y : ZB) : ZB3 :=
  ⟨readoutTerm Y true true + readoutTerm Y false false,
   readoutTerm Y true false + readoutTerm Y false true⟩

private theorem readoutTerm_at (Y : ZB) (s₁ s₂ : Bool) (u g P c y : PTm n) :
    Γ ⊢[PRAAx] inst3 (readoutTerm Y s₁ s₂) u g (pairT (pairT P c) y) ≐
      eqb (gcd u P) g *
        inst2 (if s₁ then Y.pos else Y.neg) (rem g P) y *
        part s₂ P (modSub P c u) := by
  let z := pairT (pairT P c) y
  change Γ ⊢[PRAAx] Syn.subst ![u, g, z] (readoutTerm Y s₁ s₂) ≐ _
  simp only [readoutTerm, PTm.subst_mul, subst_eqb, subst_gcd, subst_inst2,
    subst_rem, subst_part, subst_modSub, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hP : Γ ⊢[PRAAx] fstT (fstT z) ≐ P := (congrFst (fst_pair (pairT P c) y)).eqTrans (fst_pair P c)
  have hc : Γ ⊢[PRAAx] sndT (fstT z) ≐ c := (congrSnd (fst_pair (pairT P c) y)).eqTrans (snd_pair P c)
  have hy : Γ ⊢[PRAAx] sndT z ≐ y := snd_pair (pairT P c) y
  have hm := Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl u) hP) (.eqRefl g)
  have hy_part := congrInst2 (if s₁ then Y.pos else Y.neg) (congrAp2 remF (.eqRefl g) hP) hy
  have hms : Γ ⊢[PRAAx] modSub (fstT (fstT z)) (sndT (fstT z)) u ≐ modSub P c u :=
    congrAp2 remF (congrAdd hc (congrMonus hP (congrAp2 remF (.eqRefl u) hP))) hP
  have hp : Γ ⊢[PRAAx] part s₂ (fstT (fstT z)) (modSub (fstT (fstT z)) (sndT (fstT z)) u) ≐
      part s₂ P (modSub P c u) := by
    unfold part
    exact congrAp2 _ (congrSucc hP) (congrPairT hP hms)
  exact congrMul (congrMul hm hy_part) hp

private theorem readoutZB3_val (Y : ZB) (u g P c y : PTm n) :
    ZT.toZ Γ ((readoutZB3 Y).val u g (pairT (pairT P c) y)) =
      Groth.ι (Q.mk Γ (eqb (gcd u P) g)) *
        ZT.toZ Γ (Y.val (rem g P) y) *
        ZT.toZ Γ (signed P (modSub P c u)) := by
  let z := pairT (pairT P c) y
  have e_add : ∀ a b : PTm 3, inst3 (a + b) u g z = inst3 a u g z + inst3 b u g z := by
    intros; simp [inst3]
  show Groth.ι (Q.mk Γ (inst3 (readoutTerm Y true true + readoutTerm Y false false) u g z)) -
      Groth.ι (Q.mk Γ (inst3 (readoutTerm Y true false + readoutTerm Y false true) u g z)) = _
  rw [e_add, e_add]
  simp only [Q.mk_add, map_add]
  rw [natEq (readoutTerm_at Y true true u g P c y), natEq (readoutTerm_at Y false false u g P c y),
    natEq (readoutTerm_at Y true false u g P c y), natEq (readoutTerm_at Y false true u g P c y)]
  simp only [if_true, Bool.false_eq_true, if_false, ZT.toZ, ZB.val, signed, Q.mk_mul, map_mul]
  ring

/-- Explicit Möbius-divisor scalar readout for a unit-invariant signed vector `Y` modulo `P`:
`((P E) * Y)(c) = divisorReadout Y P y · C_P(c)`. -/
theorem unit_invariant_mobius_readout (Y : ZB) {P y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (hinv : Γ ⊢[PRAAx] unitInvariant Y P y) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (cyclicConv Y samples P c y P) (divisorReadout Y P y * signed P c) := by
  have hp_pos := Common.pos_of_one_le hp
  let z3 := pairT (pairT P c) y
  apply ZT.derive
  -- 1. Partition `u < P` by `g = gcd(u, P) < succ P` using `unit_invariant_gcd_orbit`
  have h_rows : ZT.toZ Γ (cyclicConv Y samples P c y P) =
      ZT.toZ Γ ((readoutZB3 Y).rows.sum P (pairT (succ P) z3)) := by
    unfold cyclicConv
    refine ZB.toZ_sum_congr _ _ _ _ P ?_
    ipra_enter [hu] with [hp, hp_pos] using [z3, ZB.subst_val]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 1) := var 0
    let Δ := lt u (S P) :: Γ.map Fm.shift
    let z3s := pairT (pairT (S P) (S c)) (S y)
    have hinv' : Δ ⊢[PRAAx] unitInvariant Y (S P) (S y) := by
      have hs : (unitInvariant Y P y).shift = unitInvariant Y (S P) (S y) :=
        subst_unitInvariant (fun i => var i.succ) Y P y
      exact (hs ▸ hinv.shift).wk
    have horb := unit_invariant_gcd_orbit Y hp hinv' hu
    have hg_pos := AnalyticNumberTheory.Order.gcd_pos_right (a := u) hp_pos
    have hg_lt_succ : Δ ⊢[PRAAx] lt (gcd u (S P)) (S P).succ :=
      Order.succ_le_succ (dvd_le' hg_pos (gcd_dvd_at hg_pos).andE₂ hp_pos)
    apply ZT.derive
    rw [ZT.toZ_eq (cyclicConv_term Y samples (S P) (S c) (S y) (S P) u),
      ZT.toZ_mul, samples_at, ZT.toZ_eq horb,
      ZT.toZ_eq (ZB3.rows_val (readoutZB3 Y) u (S P).succ z3s)]
    have hneq_all : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (S P).succ) ⟶
        LeanProofs.IPRA.neg (var 0 ≐ Syn.shift (gcd u (S P))) ⟶
        ZT.eq ((readoutZB3 Y).rowBody.val (var 0) (Syn.shift (pairT u z3s))) (ZT.ofNat zero)) := by
      refine .allI (.impI (.impI ?_))
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let g : PTm (n + 2) := var 0
      let Δ₂ := LeanProofs.IPRA.neg (g ≐ Syn.shift (gcd u (S P))) ::
        lt g (Syn.shift (S P).succ) :: Δ.map Fm.shift
      have hgu2 : Syn.shift (gcd u (S P)) = gcd (S2 u) (S2 (S P)) :=
        subst_gcd (fun i => var i.succ) u (S P)
      have hne_symm : Δ₂ ⊢[PRAAx] neg (gcd (S2 u) (S2 (S P)) ≐ g) := by
        refine .impI ?_
        have h0 : ((gcd (S2 u) (S2 (S P)) ≐ g) :: Δ₂) ⊢[PRAAx] g ≐ Syn.shift (gcd u (S P)) := by
          rw [hgu2]; exact Prf.hyp0.eqSymm
        exact (Prf.hyp (List.Mem.tail _ (List.Mem.head _))).impE h0
      have hz_sh : Syn.shift (pairT u z3s) =
          pairT (S2 u) (pairT (pairT (S2 (S P)) (S2 (S c))) (S2 (S y))) := by
        simp [S2, z3s, Syn.shift, subst_pairT]
      rw [hz_sh]
      apply ZT.derive
      rw [ZT.toZ_eq (ZB3.rowBody_val (readoutZB3 Y) (S2 u) g
        (pairT (pairT (S2 (S P)) (S2 (S c))) (S2 (S y)))),
        readoutZB3_val, natEq (eqb_of_ne hne_symm), ZT.toZ_ofNat]
      simp only [Q.mk_zero, map_zero]; ring
    rw [ZB.toZ_sum_point (readoutZB3 Y).rowBody hg_lt_succ hneq_all]
    rw [ZT.toZ_eq (ZB3.rowBody_val (readoutZB3 Y) u (gcd u (S P)) z3s),
      readoutZB3_val, natEq (eqb_of_eq (.eqRefl (gcd u (S P))))]
    simp only [Q.mk_one, map_one]; ring
  -- 2. Apply Fubini and evaluate each `g < succ P` column via `gcd_fiber_conv`
  rw [h_rows, ZB3.toZ_fubini (readoutZB3 Y) P (succ P) z3, ZT.toZ_mul]
  unfold divisorReadout
  have hsc := ZB.toZ_sum_scale (Γ := Γ) (readoutZB3 Y).cols (divisorReadoutBody Y)
    (signed P c) (succ P) (pairT P z3) (pairT P y)
  rw [hsc ?_]; · ring
  ipra_enter [_hg] with [hp_pos] using [z3, ZB.subst_val, subst_signed]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let g : PTm (n + 1) := var 0
  let z3s := pairT (pairT (S P) (S c)) (S y)
  let Δ := lt g (S P).succ :: Γ.map Fm.shift
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.cols_val (readoutZB3 Y) g (S P) z3s),
    ZT.toZ_mul, divisorReadoutBody_val]
  have hcol_scale : ZT.toZ Δ ((readoutZB3 Y).colBody.sum (S P) (pairT g z3s)) =
      ZT.toZ Δ (Y.val (rem g (S P)) (S y)) *
        ZT.toZ Δ (cyclicConv (ZB.ofNat gcdEqMask) samples (S P) (S c) (pairT (S P) g) (S P)) := by
    unfold cyclicConv
    refine ZB.toZ_sum_scale (readoutZB3 Y).colBody
      (signedDot (ZB.ofNat gcdEqMask) (shiftRevZB samples))
      (Y.val (rem g (S P)) (S y)) (S P) (pairT g z3s)
      (pairT (pairT (S P) g) (pairT (pairT (S P) (S c)) (S P))) ?_
    ipra_enter [_hu] using [z3s, ZB.subst_val, subst_rem]
    let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
    let u : PTm (n + 2) := var 0
    let Δ₂ := lt u (S2 (S P)) :: Δ.map Fm.shift
    apply ZT.derive
    rw [ZT.toZ_eq (ZB3.colBody_val (readoutZB3 Y) u (S2 g)
      (pairT (pairT (S2 (S P)) (S2 (S c))) (S2 (S y)))),
      readoutZB3_val, ZT.toZ_mul,
      ZT.toZ_eq (cyclicConv_term (ZB.ofNat gcdEqMask) samples (S2 (S P)) (S2 (S c))
        (pairT (S2 (S P)) (S2 g)) (S2 (S P)) u),
      ZT.toZ_mul, samples_at]
    have hgm : ZT.toZ Δ₂ ((ZB.ofNat gcdEqMask).val u (pairT (S2 (S P)) (S2 g))) =
        Groth.ι (Q.mk Δ₂ (eqb (gcd u (S2 (S P))) (S2 g))) := by
      have z0 : inst2 (zero : PTm 2) u (pairT (S2 (S P)) (S2 g)) = zero := by simp [inst2]
      show Groth.ι (Q.mk Δ₂ (inst2 gcdEqMask u (pairT (S2 (S P)) (S2 g)))) -
        Groth.ι (Q.mk Δ₂ (inst2 (zero : PTm 2) u (pairT (S2 (S P)) (S2 g)))) = _
      rw [z0, natEq (gcdEqMask_at u (S2 (S P)) (S2 g))]; simp
    rw [hgm]; ring
  rw [hcol_scale]
  have hfiber_eval : Δ ⊢[PRAAx] ZT.eq
      (cyclicConv (ZB.ofNat gcdEqMask) samples (S P) (S c) (pairT (S P) g) (S P))
      (ZT.ofNat (sg g * eqb (rem (S P) g) zero) * signed (quo (S P) g) one * signed (S P) (S c)) := by
    ipra_cases (zero_or_succ g) as [zg, posg] with [hp_pos]
    · have hzero_conv : ZT.toZ ((g ≐ zero) :: Δ)
          (cyclicConv (ZB.ofNat gcdEqMask) samples (S P) (S c) (pairT (S P) g) (S P)) = 0 := by
        unfold cyclicConv
        refine ZB.toZ_sum_zero_of_all _ (S P) _ ?_
        ipra_enter [_hu] with [hp_pos, zg] using [ZB.subst_val]
        let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
        let u : PTm (n + 2) := var 0
        let g2 : PTm (n + 2) := var 1
        dsimp only [Δ, S, g] at hp_pos zg ⊢
        simp only [List.map_cons, List.map_map, Fm.shift, subst_lt,
          ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] at hp_pos zg ⊢
        have hg_pos := AnalyticNumberTheory.Order.gcd_pos_right (a := u) hp_pos
        have hne0 := Prf.impI (succ_ne_zero (hg_pos.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans zg.wk)))
        apply ZT.derive
        rw [ZT.toZ_eq (cyclicConv_term (ZB.ofNat gcdEqMask) samples (S2 (S P)) (S2 (S c))
          (pairT (S2 (S P)) g2) (S2 (S P)) u), ZT.toZ_mul, ZT.toZ_ofNat]
        have z0 : inst2 (zero : PTm 2) u (pairT (S2 (S P)) g2) = zero := by simp [inst2]
        dsimp only [ZB.val, ZB.ofNat]
        rw [z0, show (⟨inst2 gcdEqMask u (pairT (S2 (S P)) g2), zero⟩ : ZT (n + 2)) =
            ZT.ofNat (inst2 gcdEqMask u (pairT (S2 (S P)) g2)) from rfl,
          ZT.toZ_ofNat, natEq ((gcdEqMask_at u (S2 (S P)) g2).eqTrans (eqb_of_ne hne0))]
        simp only [Q.mk_zero, map_zero]; ring
      have hsg0 : ((g ≐ zero) :: Δ) ⊢[PRAAx] sg g * eqb (rem (S P) g) zero ≐ zero :=
        mul_eq_zero_of_left ((Common.congrSg zg).eqTrans sg_zero)
      apply ZT.derive
      rw [hzero_conv, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq hsg0]; simp
    · ipra_cases (eq_or_ne (rem (S P) g) zero) as [dvdP, ndvdP] with [hp_pos, posg]
      · let Δ_dvd := (rem (S P) g ≐ zero) :: (g ≐ (pred g).succ) :: Δ
        have eg := eq_of_dvd' posg dvdP
        have hfc := gcd_fiber_conv hp_pos eg (S c)
        have hmask1 : Δ_dvd ⊢[PRAAx] sg g * eqb (rem (S P) g) zero ≐ one :=
          (congrMul ((Common.congrSg posg).eqTrans (sg_succ _)) (eqb_of_eq dvdP)).eqTrans (one_mul one)
        apply ZT.derive
        rw [ZT.toZ_eq hfc, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq hmask1]
        simp only [Q.mk_one, map_one]; ring
      · let Δ_nd := neg (rem (S P) g ≐ zero) :: (g ≐ (pred g).succ) :: Δ
        have hzero_conv : ZT.toZ Δ_nd
            (cyclicConv (ZB.ofNat gcdEqMask) samples (S P) (S c) (pairT (S P) g) (S P)) = 0 := by
          unfold cyclicConv
          refine ZB.toZ_sum_zero_of_all _ (S P) _ ?_
          ipra_enter [_hu] with [hp_pos, ndvdP] using [ZB.subst_val, subst_rem]
          let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
          let u : PTm (n + 2) := var 0
          let g2 : PTm (n + 2) := var 1
          dsimp only [Δ_nd, Δ, S, g, dvd, rem, LeanProofs.IPRA.neg] at hp_pos ndvdP ⊢
          simp only [List.map_cons, List.map_map, Fm.shift, Fm.subst_imp, Fm.subst_bot,
            Fm.subst_eq, subst_lt, subst_ap2, PTm.subst_pred, PTm.subst_zero,
            ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] at hp_pos ndvdP ⊢
          have hg_pos := AnalyticNumberTheory.Order.gcd_pos_right (a := u) hp_pos
          have hdvd_gP := (gcd_dvd_at hg_pos).andE₂
          dsimp only [dvd, rem] at hdvd_gP
          have hne_g := Prf.impI (ndvdP.wk.impE (dvd_congr_left Prf.hyp0 hdvd_gP.wk))
          apply ZT.derive
          rw [ZT.toZ_eq (cyclicConv_term (ZB.ofNat gcdEqMask) samples (S2 (S P)) (S2 (S c))
            (pairT (S2 (S P)) g2) (S2 (S P)) u), ZT.toZ_mul, ZT.toZ_ofNat]
          have z0 : inst2 (zero : PTm 2) u (pairT (S2 (S P)) g2) = zero := by simp [inst2]
          dsimp only [ZB.val, ZB.ofNat]
          rw [z0, show (⟨inst2 gcdEqMask u (pairT (S2 (S P)) g2), zero⟩ : ZT (n + 2)) =
              ZT.ofNat (inst2 gcdEqMask u (pairT (S2 (S P)) g2)) from rfl,
            ZT.toZ_ofNat, natEq ((gcdEqMask_at u (S2 (S P)) g2).eqTrans (eqb_of_ne hne_g))]
          simp only [Q.mk_zero, map_zero]; ring
        have hmask0 : Δ_nd ⊢[PRAAx] sg g * eqb (rem (S P) g) zero ≐ zero :=
          mul_eq_zero_of_right (eqb_of_ne ndvdP)
        apply ZT.derive
        rw [hzero_conv, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, natEq hmask0]; simp
  rw [ZT.toZ_eq hfiber_eval, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat]
  dsimp only [one, rem, quo] at *; ring

/-- Möbius-free zero-coefficient rational scalar readout (`single_place_packets.md` eq. 211–216):
for any unit-invariant signed vector `Y` modulo `P`,
`φ(P) · ((P E) * Y)(c) = ((P E) * Y)(0) · C_P(c)`. -/
theorem unit_invariant_readout (Y : ZB) {P y : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (hinv : Γ ⊢[PRAAx] unitInvariant Y P y) (c : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (phi P) * cyclicConv Y samples P c y P)
      (cyclicConv Y samples P zero y P * signed P c) := by
  have hc := unit_invariant_mobius_readout Y hp hinv c
  have h0 := unit_invariant_mobius_readout Y hp hinv zero
  have hs0 := signed_zero hp
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hc, ZT.toZ_eq h0,
    ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hs0]
  ring

#print axioms part_mod
#print axioms signed_mod
#print axioms part_modSub_zero
#print axioms signed_modSub_zero
#print axioms signed_one
#print axioms shiftRevB_at
#print axioms shiftRevZB_val
#print axioms signedDot_val
#print axioms toZ_signedDot_ofNat
#print axioms cyclicConv_term
#print axioms mulMask_at
#print axioms sum_multiples_divisor
#print axioms coprimeMaskMul_at
#print axioms shifted_multiple_conv
#print axioms subgroup_annihilate
#print axioms full_period_conv
#print axioms holder_formula
#print axioms projector_idempotent
#print axioms gcdEqMask_at
#print axioms gcd_fiber_conv
#print axioms unit_invariant_gcd_orbit
#print axioms unit_invariant_mobius_readout
#print axioms unit_invariant_readout

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
