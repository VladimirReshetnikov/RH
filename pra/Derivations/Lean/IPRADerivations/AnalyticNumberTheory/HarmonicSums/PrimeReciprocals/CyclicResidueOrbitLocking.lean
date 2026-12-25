import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GenusCharacterDichotomy
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicBlockShiftFixedAxis
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicLagrangeSeparabilityFilter
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.BlockShiftRadicalAlgebraField

/-! # General cyclic residue characters, principal norm laws, and orbit locking

Generalizes the quadratic genus-character machinery from `GenusCharacterDichotomy.lean`
to arbitrary cyclic degree `N ≥ 1`, arbitrary modulus `r ≥ 1`, arbitrary `NormTag`,
and arbitrary ambient-embedded block-shift radical tables:

1. **Section 1 (General modular and power-residue `NormTag`s, descent, and principal norm law)**:
   - `modResidueTag r := rem (var 0) (inst1 r (var 1))` and `rem_mul_cancel_of_coprime`
     (via `ModularArithmetic.inverseResidue` and `inverse_residue_mul`).
   - `powerResidueTag q e := rem (pw (var 0) (inst1 e (var 1))) (inst1 q (var 1))`,
     multiplicativity (`powerResidueTag_mul`), principal `N`-th power law
     (`powerResidueTag_on_nth_power`), cancellation (`rem_pw_mul_cancel_of_coprime`),
     and `NormTag` constructors (`modResidueTag_normTag`, `powerResidueTag_normTag`).
   - `elementNorm_pow_scale_unit`, `NormTag.enlarged_of_coprime_denom`,
     `NormTag.enlarged_of_prime_gt_denom`, and `classResidueTag_principal_eq`.
2. **Section 2 (General degree-`N` cyclic orbit locking, character coset tests, and `EulerProjection`)**:
   - `cyclic_orbitQuotient_card_eq`, `cyclic_residueOrbit_card_eq`,
     `cyclic_orbit_locks_residueTag`.
   - `cyclic_principalCoset_residueTag_eq` and `cyclic_nonPrincipal_of_residueTag_ne`.
   - `cyclic_residueOrbit_productCongruence` and `cyclic_residueOrbit_eulerProjection`.
3. **Section 3 (End-to-end ambient-injective block-shift radical packaging)**:
   - `blockShiftOrderProgram`, `blockShift_ambient_cyclicInclusion`,
     `blockShift_ambient_eulerProjection`, and `blockShift_ambient_orbit_locks_residueTag`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode (weight_id)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (integralCycle power)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerBasis integerRect integer_mul)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat matEq matMul)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (inRegAlg isCommRatAlg regRep stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (inverseResidue inverse_residue_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_one coprime_pow_right gcd_comm_one)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (mem_neg_iff mem_or_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: General residue characters, principal norm law, and descent
-- ============================================================================

section GeneralResidueCharacters

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Arbitrary-modulus residue character tag `u ↦ u mod r`. -/
def modResidueTag (r : PTm 1) : PTm 2 := rem (var 0) (inst1 r (var 1))

theorem inst2_modResidueTag (r u : PTm 1) :
    inst2 (modResidueTag r) u (var 0) = rem u r := by
  change Syn.subst ![u, var 0] (rem (var 0) (inst1 r (var 1))) = rem u r
  simp only [rem, subst_ap2, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem modResidueTag_one {r : PTm n} (hr : Γ ⊢[PRAAx] lt one r) :
    Γ ⊢[PRAAx] rem one r ≐ one :=
  (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (le_refl one) (le_of_lt hr))) hr).andE₂

private theorem pw_one_base (e : PTm n) : Γ ⊢[PRAAx] pw one e ≐ one := by
  ipra_binduct e using [pw_zero, pw_succ]
  exact (pw_succ one _).eqTrans ((congrMul Prf.hyp0 (.eqRefl one)).eqTrans (one_mul one))

private theorem pw_pw_mul (y a b : PTm n) : Γ ⊢[PRAAx] pw (pw y a) b ≐ pw y (a * b) := by
  ipra_binduct b
  · exact (pw_zero _).eqTrans
      ((pw_zero y).eqSymm.eqTrans (congrAp2 powF (mul_zero a).eqSymm (.eqRefl y)))
  · let Δ := (pw (Syn.shift (pw y a)) (var 0) ≐ pw (Syn.shift y) (Syn.shift a * var 0)) :: List.map Fm.shift Γ
    have hih : Δ ⊢[PRAAx] pw (Syn.shift (pw y a)) (var 0) ≐ pw (Syn.shift y) (Syn.shift a * var 0) := Prf.hyp0
    have hpw_sh : Syn.shift (pw y a) = pw (Syn.shift y) (Syn.shift a) := by
      simp only [Syn.shift, pw, subst_ap2]
    have h1 := (pw_succ (Syn.shift (pw y a)) (var 0)).eqTrans
      (congrMul hih (by rw [hpw_sh]; exact .eqRefl _))
    have h2 := (pw_add (Syn.shift y) (Syn.shift a * var 0) (Syn.shift a)).eqSymm.eqTrans
      (congrAp2 powF
        (by ipra_ring : Δ ⊢[PRAAx] Syn.shift a * var 0 + Syn.shift a ≐ Syn.shift a * succ (var 0))
        (.eqRefl (Syn.shift y)))
    exact h1.eqTrans h2

/-- Multiplicative cancellation modulo any `r ≥ 1` for a factor `w` with `gcd r w = 1`. -/
theorem rem_mul_cancel_of_coprime {r u v w : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] gcd r w ≐ one) :
    (Γ ⊢[PRAAx] rem (u * w) r ≐ rem (v * w) r) ↔
    (Γ ⊢[PRAAx] rem u r ≐ rem v r) := by
  constructor
  · intro h
    have hpos : Γ ⊢[PRAAx] r ≐ succ (pred r) := Common.pos_of_one_le hr
    refine .orE (zero_or_succ w) ?_ ?_
    · have hr1 : ((w ≐ zero) :: Γ) ⊢[PRAAx] r ≐ one :=
        (Gcd.gcd_zero_right r).eqSymm.eqTrans ((Gcd.congrGcd (.eqRefl r) Prf.hyp0.eqSymm).eqTrans hw.wk)
      have hrem1 (t : PTm n) : ((w ≐ zero) :: Γ) ⊢[PRAAx] rem t r ≐ zero :=
        (congrAp2 remF (.eqRefl t) hr1).eqTrans (dvd_of_multiple (one_mul t).eqSymm)
      exact (hrem1 u).eqTrans (hrem1 v).eqSymm
    · let Δ := (w ≐ succ (pred w)) :: Γ
      have hwr : Δ ⊢[PRAAx] gcd w r ≐ one := gcd_comm_one Prf.hyp0 hw.wk
      have hinv : Δ ⊢[PRAAx] rem (inverseResidue w r * w) r ≐ rem one r :=
        inverse_residue_mul w r hpos.wk hwr
      let wi := inverseResidue w r
      have cancel (t : PTm n) : Δ ⊢[PRAAx] rem ((t * w) * wi) r ≐ rem t r :=
        have hre : Δ ⊢[PRAAx] (t * w) * wi ≐ (wi * w) * t := by ipra_ring
        (congrAp2 remF hre (.eqRefl r)).eqTrans
          ((rem_mul_right_congr t hpos.wk hinv).eqTrans (congrAp2 remF (one_mul t) (.eqRefl r)))
      exact (cancel u).eqSymm.eqTrans
        ((rem_mul_right_congr wi hpos.wk h.wk).eqTrans (cancel v))
  · intro h
    exact rem_mul_right_congr w (Common.pos_of_one_le hr) h

/-- Construct a `NormTag` for `modResidueTag r` from its principal-element norm law. -/
theorem modResidueTag_normTag {M : PRAModel} {x : M.V} {E d r : PTm 1}
    (hr : le one r ∈ theory M x)
    (hprin : ∀ {u : PTm 1}, (gcd r u ≐ one) ∈ theory M x → ElementNorm M x E d u →
      (rem u r ≐ rem one r) ∈ theory M x) :
    NormTag M x E d r (modResidueTag r) where
  principal := by
    intro u hu hn
    rw [inst2_modResidueTag, inst2_modResidueTag]
    exact hprin hu hn
  mul_iff := by
    intro u v w _hu _hv hw
    rw [inst2_modResidueTag, inst2_modResidueTag, inst2_modResidueTag, inst2_modResidueTag]
    constructor
    · intro h
      exact ipra_fact [hr, hw, h] => (rem_mul_cancel_of_coprime hr hw).mp h
    · intro h
      exact ipra_fact [hr, hw, h] => (rem_mul_cancel_of_coprime hr hw).mpr h

/-- General power-residue character tag `u ↦ u^e mod q`. -/
def powerResidueTag (q e : PTm 1) : PTm 2 :=
  rem (pw (var 0) (inst1 e (var 1))) (inst1 q (var 1))

theorem inst2_powerResidueTag (q e u : PTm 1) :
    inst2 (powerResidueTag q e) u (var 0) = rem (pw u e) q := by
  change Syn.subst ![u, var 0] (rem (pw (var 0) (inst1 e (var 1))) (inst1 q (var 1))) =
    rem (pw u e) q
  simp only [rem, pw, subst_ap2, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

theorem powerResidueTag_one {q e : PTm 1} {Γ : List (Fm PTm 1)}
    (hq : Γ ⊢[PRAAx] lt one q) :
    Γ ⊢[PRAAx] inst2 (powerResidueTag q e) one (var 0) ≐ one := by
  rw [inst2_powerResidueTag]
  exact (congrAp2 remF (pw_one_base e) (.eqRefl q)).eqTrans (modResidueTag_one hq)

theorem powerResidueTag_mul {q e u v : PTm 1} {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] inst2 (powerResidueTag q e) (u * v) (var 0) ≐
      rem (inst2 (powerResidueTag q e) u (var 0) * inst2 (powerResidueTag q e) v (var 0)) q := by
  rw [inst2_powerResidueTag, inst2_powerResidueTag, inst2_powerResidueTag]
  refine (congrAp2 remF (pw_mul_bases u v e) (.eqRefl q)).eqTrans (.orE (zero_or_succ q) ?_ ?_)
  · have hq0 : ((q ≐ zero) :: Γ) ⊢[PRAAx] q ≐ zero := Prf.hyp0
    have hrem0 (t : PTm 1) : ((q ≐ zero) :: Γ) ⊢[PRAAx] rem t q ≐ t :=
      (congrAp2 remF (.eqRefl t) hq0).eqTrans (Division.rem_by_zero t)
    have hrhs := (hrem0 (rem (pw u e) q * rem (pw v e) q)).eqTrans
      (congrMul (hrem0 (pw u e)) (hrem0 (pw v e)))
    exact (hrem0 (pw u e * pw v e)).eqTrans hrhs.eqSymm
  · exact Division.rem_mul_congr_all
      (Division.rem_idempotent Prf.hyp0).eqSymm
      (Division.rem_idempotent Prf.hyp0).eqSymm

/-- Principal `N`-th power norm law for `powerResidueTag q e`:
if `y^(N * e) ≡ 1 (mod q)`, then `powerResidueTag q e` sends `y^N` to its value at `1`. -/
theorem powerResidueTag_on_nth_power {q e N y : PTm 1} {Γ : List (Fm PTm 1)}
    (hf : Γ ⊢[PRAAx] rem (pw y (N * e)) q ≐ rem one q) :
    Γ ⊢[PRAAx] inst2 (powerResidueTag q e) (pw y N) (var 0) ≐
      inst2 (powerResidueTag q e) one (var 0) := by
  rw [inst2_powerResidueTag, inst2_powerResidueTag]
  exact (congrAp2 remF (pw_pw_mul y N e) (.eqRefl q)).eqTrans
    (hf.eqTrans (congrAp2 remF (pw_one_base e).eqSymm (.eqRefl q)))

/-- Multiplicative cancellation for `u ↦ u^e mod q` under `gcd q w = 1`. -/
theorem rem_pw_mul_cancel_of_coprime {q e u v w : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] gcd q w ≐ one) :
    (Γ ⊢[PRAAx] rem (pw (u * w) e) q ≐ rem (pw (v * w) e) q) ↔
    (Γ ⊢[PRAAx] rem (pw u e) q ≐ rem (pw v e) q) := by
  have h1 (t : PTm n) : Γ ⊢[PRAAx] rem (pw (t * w) e) q ≐ rem (pw t e * pw w e) q :=
    congrAp2 remF (pw_mul_bases t w e) (.eqRefl q)
  have hwe : Γ ⊢[PRAAx] gcd q (pw w e) ≐ one := coprime_pow_right hw e
  constructor
  · intro h
    exact (rem_mul_cancel_of_coprime hq hwe).mp ((h1 u).eqSymm.eqTrans (h.eqTrans (h1 v)))
  · intro h
    exact (h1 u).eqTrans (((rem_mul_cancel_of_coprime hq hwe).mpr h).eqTrans (h1 v).eqSymm)

/-- Construct a `NormTag` for `powerResidueTag q e` from its principal-element norm law. -/
theorem powerResidueTag_normTag {M : PRAModel} {x : M.V} {E d q e : PTm 1}
    (hq : le one q ∈ theory M x)
    (hprin : ∀ {u : PTm 1}, (gcd q u ≐ one) ∈ theory M x → ElementNorm M x E d u →
      (rem (pw u e) q ≐ rem one q) ∈ theory M x) :
    NormTag M x E d q (powerResidueTag q e) where
  principal := by
    intro u hu hn
    rw [inst2_powerResidueTag, inst2_powerResidueTag]
    have h1 := hprin hu hn
    have h2 : (rem one q ≐ rem (pw one e) q) ∈ theory M x :=
      of_derivation (M := M) (x := x) .nil
        (congrAp2 remF (pw_one_base e).eqSymm (.eqRefl q))
    exact ipra_fact [h1, h2] => h1.eqTrans h2
  mul_iff := by
    intro u v w _hu _hv hw
    rw [inst2_powerResidueTag, inst2_powerResidueTag, inst2_powerResidueTag, inst2_powerResidueTag]
    constructor
    · intro h
      exact ipra_fact [hq, hw, h] => (rem_pw_mul_cancel_of_coprime hq hw).mp h
    · intro h
      exact ipra_fact [hq, hw, h] => (rem_pw_mul_cancel_of_coprime hq hw).mpr h

/-- Every pure scalar power `k^d` is an integral element norm `ElementNorm M x E d (k^d)`. -/
theorem elementNorm_pow_scale_unit {M : PRAModel} {x : M.V} {E e d D : PTm 1}
    (ord : orderData E e d D ∈ theory M x) (k : PTm 1) :
    ElementNorm M x E d (pw k d) := by
  refine ⟨scaleMat (natCode k) e d one,
    ipra_fact [ord] => integer_scale k ord.andE₂.andE₂.andE₁, ?_⟩
  ipra_derive [ord]
  exact ((norm_dilation k ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁).eqTrans
    ((congrMul (.eqRefl (pw k d)) (norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁)).eqTrans
      (Common.mul_one_right (pw k d)))).eqSymm

private theorem enlarged_d_eq_cr (r : OrderProgram) : r.enlarged.d = r.d := rfl

/-- Descent of a `NormTag` from an order `p` to its computed maximal overorder `p.enlarged`
whenever the character modulus `r` is coprime to `p.denom`. -/
theorem NormTag_enlarged_of_coprime_denom {M : PRAModel} {x : M.V} {p : OrderProgram}
    {r : PTm 1} {F : PTm 2}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (t : NormTag M x p.E p.d r F)
    (hcop : (gcd r p.denom ≐ one) ∈ theory M x) :
    NormTag M x p.enlarged.E p.enlarged.d r F where
  principal := by
    intro u hu hn
    obtain ⟨X, ix, hux⟩ := hn
    let w := pw p.denom p.d
    have hw : (gcd r w ≐ one) ∈ theory M x := ipra_fact [hcop] => coprime_pow_right hcop p.d
    have ix' : integerRect X p.d one ∈ theory M x :=
      (congrArg (fun d₀ => integerRect X d₀ one ∈ theory M x) (enlarged_d_eq_cr p)).mp ix
    have hux' : (u ≐ norm p.enlarged.E p.d X) ∈ theory M x :=
      (congrArg (fun d₀ => (u ≐ norm p.enlarged.E d₀ X) ∈ theory M x) (enlarged_d_eq_cr p)).mp hux
    have hnuw : ElementNorm M x p.E p.d (u * w) := by
      refine ⟨matMul p.basis X p.d p.d one,
        ipra_fact [ord, ix'] => integer_mul (OrderProgram.basis_data (p := p) ord).andE₁ ix', ?_⟩
      ipra_derive [ord, ix', hux']
      exact ((congrMul hux' (.eqRefl w)).eqTrans (mul_comm _ w)).eqTrans
        (OrderProgram.basis_norm X ord ix').eqSymm
    have hn1w : ElementNorm M x p.E p.d (one * w) :=
      (elementNorm_pow_scale_unit ord p.denom).congr (of_derivation (M := M) (x := x) .nil (one_mul w).eqSymm)
    exact t.compare hu (of_derivation (M := M) (x := x) .nil (coprime_one r)) hw hnuw hn1w
  mul_iff := t.mul_iff

/-- Convenience descent of a `NormTag` to `p.enlarged` when `r` is a prime larger than `p.denom`. -/
theorem NormTag_enlarged_of_prime_gt_denom {M : PRAModel} {x : M.V} {p : OrderProgram}
    {r : PTm 1} {F : PTm 2}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (t : NormTag M x p.E p.d r F)
    (hr : prime r ∈ theory M x)
    (hlt : lt p.denom r ∈ theory M x) :
    NormTag M x p.enlarged.E p.enlarged.d r F := by
  have hpos : le one p.denom ∈ theory M x :=
    ipra_fact [ord] => (OrderProgram.chosen (p := p) ord).andE₂.andE₁
  have hndvd : neg (dvd r p.denom) ∈ theory M x :=
    ipra_fact [hpos, hlt] => Common.not_dvd_of_lt hpos hlt
  have hcop : (gcd r p.denom ≐ one) ∈ theory M x :=
    ipra_fact [hr, hndvd] => gcd_prime hr hndvd
  exact NormTag_enlarged_of_coprime_denom ord t hcop

/-- Principal ideal norm law for `classResidueTag`: on any order `u` with a `NormTag`
at modulus `r ∣ k`, `classResidueTag` sends `u.principal` to `inst2 F₀ one (var 0)`. -/
theorem classResidueTag_principal_eq {M : PRAModel} {x : M.V} {u : OrderProgram}
    {k r : PTm 1} {F₀ : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.E u.e u.d u.D k)
    (t : NormTag M x u.E u.d r F₀)
    (hr : dvd r k ∈ theory M x) :
    (inst2 (classResidueTag u.E u.e u.d u.D k F₀) u.principal (var 0) ≐
      inst2 F₀ one (var 0)) ∈ theory M x := by
  have hid_full := ipra_fact [ord_u] => order_ideal ord_u
  have hcop1 : (gcd r (weight (identityMat u.d) u.d) ≐ one) ∈ theory M x := by
    ipra_derive []
    with_reducible ipra_rw [weight_id u.d] using [Gcd.congrGcd]
    exact coprime_one r
  have h1 := t.index pres_u ord_u hr hid_full hcop1
  ipra_derive [h1]
  with_reducible ipra_rw [weight_id u.d] at h1 using [subst_inst2]
  exact h1

end GeneralResidueCharacters

-- ============================================================================
-- Section 2: General degree-N cyclic orbit locking and EulerProjection
-- ============================================================================

section GeneralCyclicOrbitLocking

private theorem enlarged_presentations_denom_cr {M : PRAModel} {x : M.V} {r : OrderProgram}
    (ord : orderData r.E r.e r.d r.D ∈ theory M x) :
    ClassPresentations M x r.enlarged.E r.enlarged.e r.enlarged.d r.enlarged.D
      (classDenominator r.d r.enlarged.D) :=
  (congrArg
    (fun d₀ => ClassPresentations M x r.enlarged.E r.enlarged.e r.enlarged.d r.enlarged.D
      (classDenominator d₀ r.enlarged.D)) (enlarged_d_eq_cr r)).mp
    (OrderProgram.enlarged_presentations (p := r) ord)

private theorem orbitQuotient_G_eq_cr {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {U : PTm 2} {k a b : PTm 1} :
    (inst2 (orbitQuotient p q U k).G a (var 0) ≐
     inst2 (orbitQuotient p q U k).G b (var 0)) ∈ theory M x := by
  change (inst2 (zero : PTm 2) a (var 0) ≐ inst2 (zero : PTm 2) b (var 0)) ∈ theory M x
  simp only [inst2, ConciseIPRA.PTm.subst_zero]
  ipra_derive []
  exact .eqRefl (zero : PTm 1)

private theorem opaque_residueOrbit_finer_cr {M : PRAModel} {x : M.V}
    {v u : OrderProgram} {k : PTm 1} {F U : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    {a b : PTm 1}
    (ha : (orbitQuotient v u U k).Live M x a)
    (hb : (orbitQuotient v u U k).Live M x b)
    (hlab : ((u.tagImage F (orbitReader v u U k)).label a ≐
      (u.tagImage F (orbitReader v u U k)).label b) ∈ theory M x) :
    ((orbitQuotient v u U k).label a ≐ (orbitQuotient v u U k).label b) ∈ theory M x := by
  have hG := ((ClassImage.equal_tags (b := u.tagImage F (orbitReader v u U k)) ord_u ha hb).mp hlab).2
  exact (ClassImage.equal_tags (b := orbitQuotient v u U k) ord_u ha hb).mpr
    ⟨hG, orbitQuotient_G_eq_cr⟩

private theorem opaque_tagImage_productCongruence_cr
    {M : PRAModel} {x : M.V} {v u : OrderProgram} {k_s k_p r : PTm 1} {F₀ U : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.E u.e u.d u.D k_p)
    (t : NormTag M x u.E u.d r F₀)
    (hr : dvd r k_p ∈ theory M x)
    (hhom : ClassHom M x v u k_s k_p U) :
    (u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀)
      (orbitReader v u U k_p)).ProductCongruence M x k_p :=
  ClassImage.product_congruence
    (M := M) (x := x)
    (b := u.tagImage (classResidueTag u.E u.e u.d u.D k_p F₀) (orbitReader v u U k_p))
    (k := k_p)
    ord_u pres_u (t.congruence pres_u ord_u hr) hhom.orbit_congruence

/-- Exact cardinality `N` of `orbitQuotient` at any target presentation modulus `k_q`,
transferred from `(maximalCyclicQuotient p q S P N).card ≐ N`. -/
theorem cyclic_orbitQuotient_card_eq {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q : PTm 1}
    (c : CyclicInclusion M x p q S P I N)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (hmax : ((maximalCyclicQuotient p q S P N).card ≐ N) ∈ theory M x) :
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p S) P N
    let U := normReader p.enlarged q.enlarged ν N k_p
    ((orbitQuotient p.enlarged q.enlarged U k_q).card ≐ N) ∈ theory M x := by
  intro k_p ν U
  have pres_p := enlarged_presentations_denom_cr (r := p) c.inclusion.target
  have pres_q0 := enlarged_presentations_denom_cr (r := q) c.inclusion.source
  have f0 := c.cyclic.relativeNorm.classHom pres_p pres_q0
  have fq := c.cyclic.relativeNorm.classHom pres_p pres_q
  have heq := orbitQuotient_card_eq_of_presentations fq f0
  exact ipra_fact [heq, hmax] => heq.eqTrans hmax

/-- Exact cardinality `N` for the joint `classResidueTag × orbitReader` image
for any degree-`N` `CyclicInclusion`. -/
theorem cyclic_residueOrbit_card_eq {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x p q S P I N)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (hmax : ((maximalCyclicQuotient p q S P N).card ≐ N) ∈ theory M x) :
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p S) P N
    let U := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged U k_q
    ((q.enlarged.tagImage F G).card ≐ N) ∈ theory M x := by
  intro k_p ν U F G
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) c.inclusion.source).data
  have pres_p := enlarged_presentations_denom_cr (r := p) c.inclusion.target
  have hge := classImage_card_le_of_finer
    (F₁ := G) (G₁ := zero) (F₂ := F) (G₂ := G)
    ord_qe (fun ha hb hlab => opaque_residueOrbit_finer_cr ord_qe ha hb hlab)
  have hq := cyclic_orbitQuotient_card_eq c pres_q hmax
  have hle := c.residueOrbit_card_le orig pres_p pres_q t hr htag_one
  exact ipra_fact [hge, hq, hle] => le_antisymm hle (le_congr hq (.eqRefl _) hge)

/-- General degree-`N` orbit locking: `tagImage F G` and `orbitQuotient` induce
identical equivalence relations on active classes of `q.enlarged`, and equal norm-orbit
cosets force equal `classResidueTag` values. -/
theorem cyclic_orbit_locks_residueTag {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x p q S P I N)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (hmax : ((maximalCyclicQuotient p q S P N).card ≐ N) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p S) P N
    let U := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged U k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged U k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro k_p ν U F G
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) c.inclusion.source).data
  have pres_p := enlarged_presentations_denom_cr (r := p) c.inclusion.target
  have hq := cyclic_orbitQuotient_card_eq c pres_q hmax
  have hle := c.residueOrbit_card_le orig pres_p pres_q t hr htag_one
  have hle' : le (q.enlarged.tagImage F G).card (orbitQuotient p.enlarged q.enlarged U k_q).card ∈ theory M x :=
    ipra_fact [hq, hle] => le_congr (.eqRefl _) hq.eqSymm hle
  have hlock := (classImage_label_eq_iff_of_finer_of_card_le
    (F₁ := G) (G₁ := zero) (F₂ := F) (G₂ := G) ord_qe
    (fun ha' hb' hlab => opaque_residueOrbit_finer_cr ord_qe ha' hb' hlab) hle').2 ha hb
  refine ⟨hlock, fun hG => ?_⟩
  have hqo : ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐
      (orbitQuotient p.enlarged q.enlarged U k_q).label b) ∈ theory M x :=
    (ClassImage.equal_tags (b := orbitQuotient p.enlarged q.enlarged U k_q) ord_qe ha hb).mpr
      ⟨hG, orbitQuotient_G_eq_cr⟩
  exact ((ClassImage.equal_tags (b := q.enlarged.tagImage F G) ord_qe ha hb).mp (hlock.mpr hqo)).1

/-- Every active class in the principal norm coset of `p.enlarged → q.enlarged`
takes the principal character value `inst2 F₀ one (var 0)` under `classResidueTag`. -/
theorem cyclic_principalCoset_residueTag_eq {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q r B₀ a : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x p q S P I N)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (hmax : ((maximalCyclicQuotient p q S P N).card ≐ N) ∈ theory M x)
    (ha : q.enlarged.Active M x a)
    (hcoset :
      let k_p := classDenominator p.d p.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p S) P N
      let U := normReader p.enlarged q.enlarged ν N k_p
      ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐ zero) ∈ theory M x) :
    (inst2 (classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀) a (var 0) ≐
      inst2 F₀ one (var 0)) ∈ theory M x := by
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p S) P N
  let U := normReader p.enlarged q.enlarged ν N k_p
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) c.inclusion.source).data
  have pres_p := enlarged_presentations_denom_cr (r := p) c.inclusion.target
  have fq := c.cyclic.relativeNorm.classHom pres_p pres_q
  have hp_act : q.enlarged.Active M x q.enlarged.principal :=
    ClassImage.principal_live (b := orbitQuotient p.enlarged q.enlarged U k_q) ord_qe
  have hmem := (fq.quotient_zero_iff ha).mp hcoset
  have hG := (fq.orbit_unit_iff ha).mpr hmem
  have hF_eq := (cyclic_orbit_locks_residueTag c orig pres_q t hr htag_one hmax ha hp_act).2 hG
  have hF_1 := classResidueTag_principal_eq ord_qe pres_q t hr
  exact ipra_fact [hF_eq, hF_1] => hF_eq.eqTrans hF_1

/-- Contrapositive character test: any active class whose `classResidueTag` differs
from `inst2 F₀ one (var 0)` lies outside the principal norm coset. -/
theorem cyclic_nonPrincipal_of_residueTag_ne {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q r B₀ a : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x p q S P I N)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (hmax : ((maximalCyclicQuotient p q S P N).card ≐ N) ∈ theory M x)
    (ha : q.enlarged.Active M x a)
    (hne : neg (inst2 (classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀)
      a (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p S) P N
    let U := normReader p.enlarged q.enlarged ν N k_p
    neg ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐ zero) ∈ theory M x := by
  refine mem_neg_iff.mpr (fun h0 => ?_)
  exact (mem_neg_iff.mp hne) (cyclic_principalCoset_residueTag_eq c orig pres_q t hr htag_one hmax ha h0)

/-- General `ProductCongruence` for the joint `classResidueTag × orbitReader` image
on `q.enlarged`. -/
theorem cyclic_residueOrbit_productCongruence {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q r : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x p q S P I N)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x) :
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p S) P N
    let U := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged U k_q
    (q.enlarged.tagImage F G).ProductCongruence M x k_q := by
  intro k_p ν U F G
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) c.inclusion.source).data
  have pres_p := enlarged_presentations_denom_cr (r := p) c.inclusion.target
  have fq := c.cyclic.relativeNorm.classHom pres_p pres_q
  exact @opaque_tagImage_productCongruence_cr M x p.enlarged q.enlarged k_p k_q r F₀ U
    ord_qe pres_q t hr fq

/-- General degree-`N` `EulerProjection` for any `CyclicInclusion`, obtained from
`SelectedProjection.euler` and `cyclic_residueOrbit_productCongruence`. -/
theorem cyclic_residueOrbit_eulerProjection {M : PRAModel} {x : M.V}
    {p q : OrderProgram} {S P I N k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (c : CyclicInclusion M x p q S P I N)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p S) P N
    let U := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged U k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  intro k_p ν U F G
  have pres_p := enlarged_presentations_denom_cr (r := p) c.inclusion.target
  exact @OrderProgram.SelectedProjection.euler M x q p B₀ N k_q F G
    (c.residueOrbit_selectedProjection orig pres_p pres_q t hr htag_one)
    c.inclusion.source pres_q
    (cyclic_residueOrbit_productCongruence c pres_q t hr)

end GeneralCyclicOrbitLocking

-- ============================================================================
-- Section 3: End-to-end ambient-injective block-shift radical packaging
-- ============================================================================

section AmbientBlockShiftPackaging

/-- Standard `OrderProgram` for a degree-`d` algebra table `E` with unit `stdCol d zero`. -/
def blockShiftOrderProgram (E d : PTm 1) : OrderProgram :=
  ⟨E, stdCol d zero, d, basisBound E d⟩

private theorem commAlg_stdCol_of_unit {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}
    (h0 : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (huq : Γ ⊢[PRAAx] matEq e (stdCol d zero) d one) :
    Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d := by
  refine RationalCommutingBasis.algebra (.allI (.impI ?_)) h0.andE₂
  have h0' := h0.shift; unfold Fm.shift at h0'
  rw [RationalStarAlgebraTraceForm.subst_isCommRatAlg] at h0'
  have huq' : List.map Fm.shift Γ ⊢[PRAAx] matEq (Syn.shift e) (Syn.shift (stdCol d zero)) (Syn.shift d) one := by
    have h := huq.shift; unfold Fm.shift at h
    rw [RationalMatrixAlgebra.subst_matEq, InductTactics.subst_one] at h
    exact h
  have hi : (lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ) ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have hat := RationalStarAlgebraTraceForm.isRatAlg_rightUnit_at h0'.andE₁.wk hi
  exact RationalMatrixAlgebra.matEq_trans
    (RationalMatrixAlgebra.matMul_congr_right _ _ _ _ (RationalMatrixAlgebra.matEq_symm huq'.wk)) hat

/-- Build a `CyclicInclusion` for a block-shift radical table whose field law comes
from a left-invertible embedding into an ambient rational field `Ω`. -/
theorem blockShift_ambient_cyclicInclusion
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B U N Ω aΩ r_a J₀ ω L : PTm 1}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : RationalBlockAlgebraDeterminant.isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left : matEq
      (matMul L (radicalAmbientEmbed (regRep Ω r_a ω) J₀ N q.d r_a (N * q.d)) (N * q.d) r_a (N * q.d))
      (identityMat (N * q.d)) (N * q.d) (N * q.d) ∈ theory M x) :
    let p := blockShiftOrderProgram E (N * q.d)
    CyclicInclusion M x p q (blockPowerAction U N q.d) (projection N q.d) (inclusion N q.d) N := by
  intro p
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * q.d))
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [ord_q, fldΩ, hN, unit_q, htab, hB, iB, wf, hbase, hroot, left]
    have hh := ord_q.andE₂.andE₂.andE₂.andE₂
    have commF := commAlg_stdCol_of_unit ord_q.andE₁.andE₁ unit_q
    have hB' := RationalMatrixAlgebra.matEq_trans hB
      (RationalStarAlgebraTraceForm.regRep_congr_matEq
        (RationalMatrixAlgebra.matMul_congr_right B q.d q.d one unit_q))
    have hd := Common.one_le_mul N q.d hN hh
    exact ipra_and [
      blockShift_isRatField_of_ambient_retraction commF fldΩ hN hh (.eqRefl (N * q.d)) htab hB' hbase hroot left,
      blockShift_integerBasis hN hh (.eqRefl (N * q.d)) htab ord_q.andE₂.andE₁ iB wf,
      integer_stdCol (N * q.d) zero hd,
      basis_bound E (N * q.d),
      hd]
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (RationalMatrixAlgebra.matEq_refl _ _ _)
  exact blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc

/-- End-to-end `EulerProjection` for a block-shift radical table embedded into an
ambient rational field `Ω` via a left-invertible `radicalAmbientEmbed`. -/
theorem blockShift_ambient_eulerProjection
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B U N Ω aΩ r_a J₀ ω L k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : RationalBlockAlgebraDeterminant.isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left : matEq
      (matMul L (radicalAmbientEmbed (regRep Ω r_a ω) J₀ N q.d r_a (N * q.d)) (N * q.d) r_a (N * q.d))
      (identityMat (N * q.d)) (N * q.d) (N * q.d) ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let p := blockShiftOrderProgram E (N * q.d)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  intro p k_p ν W F G
  have c := blockShift_ambient_cyclicInclusion ord_q fldΩ hN unit_q htab hB iB hcyc wf hbase hroot left
  have orig : matEq (matMul (blockPowerAction U N q.d) (inclusion N q.d) p.d p.d q.d)
      (inclusion N q.d) p.d q.d ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * q.d))
  exact cyclic_residueOrbit_eulerProjection c orig pres_q t hr htag_one

/-- End-to-end orbit locking for an ambient-embedded block-shift radical table
given the cyclic-quotient lower bound `N ≤ (maximalCyclicQuotient ...).card`. -/
theorem blockShift_ambient_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B U N Ω aΩ r_a J₀ ω L k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : RationalBlockAlgebraDeterminant.isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left : matEq
      (matMul L (radicalAmbientEmbed (regRep Ω r_a ω) J₀ N q.d r_a (N * q.d)) (N * q.d) r_a (N * q.d))
      (identityMat (N * q.d)) (N * q.d) (N * q.d) ∈ theory M x)
    (hlow : le N (maximalCyclicQuotient (blockShiftOrderProgram E (N * q.d)) q
      (blockPowerAction U N q.d) (projection N q.d) N).card ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := blockShiftOrderProgram E (N * q.d)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro p k_p ν W F G
  have c := blockShift_ambient_cyclicInclusion ord_q fldΩ hN unit_q htab hB iB hcyc wf hbase hroot left
  have orig : matEq (matMul (blockPowerAction U N q.d) (inclusion N q.d) p.d p.d q.d)
      (inclusion N q.d) p.d q.d ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * q.d))
  have hmax := c.maximalCyclicQuotient_card_eq orig hlow
  exact cyclic_orbit_locks_residueTag c orig pres_q t hr htag_one hmax ha hb

end AmbientBlockShiftPackaging

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
