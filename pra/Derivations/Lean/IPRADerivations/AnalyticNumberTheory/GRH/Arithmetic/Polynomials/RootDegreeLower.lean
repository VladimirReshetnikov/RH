import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootDegreeUpper
import IPRADerivations.Algebra.FiniteFields.FormalDerivative
import IPRADerivations.Algebra.FiniteFields.FrobeniusDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorIrreducible

/-!
# `rootDegree` for `k ≥ 2`, part 3: the lower bound and exact exponent `gcd(m, p^k − 1)`

For `p` passing the prime test (`primeCode(p) ≥ 1`), `p ≥ 2`, `m ≥ 1`, `K ≥ 1`, and `g = gcd(m, p^K − 1)`:

    g ≤ factorSum(p, K, g, p ∸ 1) ≤ factorSum(p, K, m, p ∸ 1),

hence combining with `RootDegreeUpper.root_degree_le_gcd`:

    factorSum(p, K, m, p ∸ 1) = g        (`factor_sum_eq_gcd`),
    rootDegree(m, 0, 0, 1, p, K) = g      (`root_degree_eq_gcd`).

The key steps:
1. `dvd_of_divides_cyc`: any valid irreducible `(e, a)` dividing `X^g − 1` (`g ∣ p^K − 1`) satisfies
   `e ∣ K` (via `Algebra.FiniteFields.degree_dvd_of_power_one`), so
   `maskVal(four p K g (p ∸ 1), e − 1) = 1`.
2. `factor_sum_le_of_dvd`: since `g ∣ m`, every label dividing `X^g − 1` also divides `X^m − 1`
   (using `Algebra.FiniteFields.CyclotomicRoots` and `Riemann.AggregateOrder.agg_mono`), giving
   `factorSum(p, K, g, p ∸ 1) ≤ factorSum(p, K, m, p ∸ 1)`.
3. Product-tracked residual scan `prodOut`: pairs `ScanState.outAt` with the running product `P` of
   all charged labels at width `N' = succ (WordField.width (g + g))`, maintaining `P · D = X^g − 1`:
   * Every charged step divides `X^g − 1` (`step_divides_cyc`), so `e ∣ K` and `factorSum` covers the
     total charge `c` (`charge_le_factor_sum`).
   * If the final residual degree `r` were `≥ 1`, `Annihilator.least_spec` / `field` / `divides_modulus`
     at `1` would produce a valid irreducible `(e₀, a₀)` dividing the residual `(r, D)`, hence dividing
     `X^g − 1`, which by `ScanSurvival.surv_outer` survived to its own scan step and was multiplied into `P`.
     Persistence along the remaining scan steps forces `(e₀, a₀)² ∣ X^g − 1`, contradicting
     `Algebra.FiniteFields.not_sq_dvd_cyc` (`final_residual_zero`).
   * Hence `r = 0`, so `g = r + c = c ≤ factorSum(p, K, g, p ∸ 1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Signum (sg)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Private shift helpers -/

private theorem rd_shf_monus (a b : PTm k) :
    Syn.shift (monus a b) = monus (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, PTm.subst_monus]

private theorem rd_shf_succ (a : PTm k) :
    Syn.shift (succ a) = succ (Syn.shift a) := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_succ]

private theorem rd_shf_zero :
    Syn.shift (zero : PTm k) = zero := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_zero]

private theorem rd_shf_num (n : Nat) :
    Syn.shift (num n : PTm k) = num n := by
  simp only [Syn.shift, PTm.subst_num]

private theorem rd_shf_ap1 (f : PR 1) (a : PTm k) :
    Syn.shift (ap1 f a) = ap1 f (Syn.shift a) := by
  simp only [Syn.shift, subst_ap1]

private theorem rd_shf_ap2 (f : PR 2) (a b : PTm k) :
    Syn.shift (ap2 f a b) = ap2 f (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]

private theorem rd_shf_mul (a b : PTm k) :
    Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  simp only [Syn.shift, PTm.subst_mul]

private theorem rd_shf_width (d : PTm k) :
    Syn.shift (WordField.width d) = WordField.width (Syn.shift d) :=
  WordField.subst_width _ d

/-! ## Step 1: an irreducible divisor of `X^g − 1` has degree dividing `K` -/

/-- Any valid irreducible `(e, a)` dividing `X^g − 1` (`g ∣ p^K − 1`) satisfies `e ∣ K`. -/
theorem dvd_of_divides_cyc {p K e a g : PTm k}
    (f : Γ ⊢[PRAAx] WordField.valid p e a)
    (hg : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero)))
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a g (monus p (succ zero))) ≐ succ zero) :
    Γ ⊢[PRAAx] dvd e K :=
  Algebra.FiniteFields.degree_dvd_of_power_one f hg hgp
    (Algebra.FiniteFields.power_of_rmod f hg (le_add_right e g) (le_add_left g e)
      (WordField.RootDegree.rmod_cyc_of_divides (WordField.base f) f.andE₂.andE₂.andE₁ hg
        (le_add_left g e) hdiv))

/-- Divisibility `t + 1 ∣ W 1` makes `maskVal W t = 1`. -/
theorem mask_one_of_dvd {W : Fin 4 → PTm k} {t : PTm k}
    (hdvd : Γ ⊢[PRAAx] dvd (t + num 1) (W 1)) :
    Γ ⊢[PRAAx] maskVal W t ≐ succ zero := by
  have hs : Γ ⊢[PRAAx] t + num 1 ≐ succ t := (succ_eq_add_one' (.eqRefl t)).eqSymm
  have hq := quotient_eq_at (W 1) hs
  have hdm := Prf.andE₁ (div_mod_at (Γ := Γ) (x := W 1) hs)
  have hmul : Γ ⊢[PRAAx] W 1 ≐ ap2 quotientR (W 1) (t + num 1) * (t + num 1) :=
    hdm.eqTrans ((congrAdd (mul_comm _ _) hdvd).eqTrans
      ((add_zero _).eqTrans (congrMul hq.eqSymm (.eqRefl _))))
  have hmon : Γ ⊢[PRAAx] monus (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1)) ≐ zero :=
    (congrMonus hmul (.eqRefl _)).eqTrans (monus_self _)
  have hb1 : Γ ⊢[PRAAx] leBit (monus (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1))) (num 0) ≐ succ zero :=
    leBit_of_le (le_congr hmon.eqSymm (.eqRefl _) (le_refl zero))
  have hb2 : Γ ⊢[PRAAx] leBit (num 0) (monus (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1))) ≐ succ zero :=
    leBit_of_le (le_congr (.eqRefl _) hmon.eqSymm (le_refl zero))
  exact (congrMul hb1 hb2).eqTrans (one_mul _)

/-! ## Step 2: `factorSum` is monotone under divisibility of the modulus exponent -/

theorem label_le_of_dvd {p e a g m : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (he : Γ ⊢[PRAAx] le (succ zero) e) (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hg : Γ ⊢[PRAAx] le (succ zero) g) (hgm : Γ ⊢[PRAAx] dvd g m)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] le (labelBit p e a g (monus p (succ zero)))
      (labelBit p e a m (monus p (succ zero))) := by
  refine .orE (bit_cases (labelBit_le_one p e a g (monus p (succ zero))))
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)) ?_
  have acc := labelBit_accepts (Prf.hyp0 : (labelBit p e a g (monus p (succ zero)) ≐ succ zero) :: Γ ⊢[PRAAx] _)
  have hirr : _ ⊢[PRAAx] app PacketPolynomial.irred (three p e a) ≐ succ zero :=
    le_antisymm (irred_le_one _ _ _) acc.andE₁
  have f : _ ⊢[PRAAx] WordField.valid p e a := .andI hpc.wk (.andI he.wk (.andI ha.wk hirr))
  have hrg : _ ⊢[PRAAx] WordField.power p e a (WordField.Annihilator.point p e a) g ≐ succ zero :=
    Algebra.FiniteFields.power_of_rmod f hg.wk (le_add_right e g) (le_add_left g e)
      (WordField.RootDegree.rmod_cyc_of_divides (WordField.base f) ha.wk hg.wk (le_add_left g e) acc.andE₂)
  have em : ((labelBit p e a g (monus p (succ zero)) ≐ succ zero) :: Γ) ⊢[PRAAx] _ :=
    DiophantineNumberTheory.Coprime.eq_of_dvd' (Common.pos_of_one_le hg.wk) hgm.wk
  have hrm : _ ⊢[PRAAx] WordField.power p e a (WordField.Annihilator.point p e a) m ≐ succ zero :=
    (Algebra.FiniteFields.power_congr em).eqTrans
      ((WordField.power_mul f (WordField.Annihilator.point_lt f) g _).eqTrans
        ((Algebra.FiniteFields.power_base_congr _ hrg).eqTrans (WordField.one_power f _)))
  have hdm := WordField.RootDegree.divides_of_rmod (WordField.base f) ha.wk hm.wk (le_add_right e m) (le_add_left m e)
    (Algebra.FiniteFields.rmod_of_power f hm.wk (le_add_right e m) (le_add_left m e) hrm)
  exact le_congr Prf.hyp0.eqSymm ((congrMul hirr hdm).eqTrans (one_mul _)).eqSymm (le_refl _)

/-- For `1 ≤ g ∣ m`, `factorSum(p, K, g, p ∸ 1) ≤ factorSum(p, K, m, p ∸ 1)`. -/
theorem factor_sum_le_of_dvd {p K g m : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hg : Γ ⊢[PRAAx] le (succ zero) g) (hgm : Γ ⊢[PRAAx] dvd g m)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.factorSum (four p K g (monus p (succ zero))))
      (app PacketPolynomial.factorSum (four p K m (monus p (succ zero)))) := by
  have hgpos := Common.pos_of_one_le hg
  have hgle := DiophantineNumberTheory.Coprime.dvd_le' hgpos hgm (Common.pos_of_one_le hm)
  have hws1 : (fun i : Fin 4 => Syn.shift (four p K g (monus p (succ zero)) i)) =
      four (Syn.shift p) (Syn.shift K) (Syn.shift g) (monus (Syn.shift p) (succ zero)) := by
    simp only [shift_four_fun, rd_shf_monus, rd_shf_succ, rd_shf_zero]
  have hws2 : (fun i : Fin 4 => Syn.shift (four p K m (monus p (succ zero)) i)) =
      four (Syn.shift p) (Syn.shift K) (Syn.shift m) (monus (Syn.shift p) (succ zero)) := by
    simp only [shift_four_fun, rd_shf_monus, rd_shf_succ, rd_shf_zero]
  have hpc' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
    have h0 := Order.shift_le hpc; rw [rd_shf_succ, rd_shf_zero, rd_shf_ap1] at h0; exact h0
  have hg' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift g) := by
    have h0 := Order.shift_le hg; rw [rd_shf_succ, rd_shf_zero] at h0; exact h0
  have hgm' : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift g) (Syn.shift m) := by
    have h0 := Order.shift_eq hgm; rw [shf_rem, rd_shf_zero] at h0; exact h0
  have hm' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift m) := by
    have h0 := Order.shift_le hm; rw [rd_shf_succ, rd_shf_zero] at h0; exact h0
  have hrow : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift g) ⟶
      le (bodyAt fsBody (var 0) (four (Syn.shift p) (Syn.shift K) (Syn.shift g) (monus (Syn.shift p) (succ zero))))
        (bodyAt fsBody (var 0) (four (Syn.shift p) (Syn.shift K) (Syn.shift m) (monus (Syn.shift p) (succ zero)))) := by
    refine .impI (le_congr (readFs _ _).eqSymm (readFs _ _).eqSymm ?_)
    refine Common.mul_le_mul (le_refl _) ?_
    let Δ := lt (var 0) (Syn.shift g) :: Γ.map Fm.shift
    have hcs1 : (fun i : Fin 5 => Syn.shift (Fin.cases (motive := fun _ => PTm (k + 1)) (var 0)
        (four (Syn.shift p) (Syn.shift K) (Syn.shift g) (monus (Syn.shift p) (succ zero))) i)) =
        Fin.cases (Syn.shift (var 0 : PTm (k + 1)))
          (four (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift K)) (Syn.shift (Syn.shift g))
            (monus (Syn.shift (Syn.shift p)) (succ zero))) := by
      simp only [shift_cases_four, rd_shf_monus, rd_shf_succ, rd_shf_zero]
    have hcs2 : (fun i : Fin 5 => Syn.shift (Fin.cases (motive := fun _ => PTm (k + 1)) (var 0)
        (four (Syn.shift p) (Syn.shift K) (Syn.shift m) (monus (Syn.shift p) (succ zero))) i)) =
        Fin.cases (Syn.shift (var 0 : PTm (k + 1)))
          (four (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift K)) (Syn.shift (Syn.shift m))
            (monus (Syn.shift (Syn.shift p)) (succ zero))) := by
      simp only [shift_cases_four, rd_shf_monus, rd_shf_succ, rd_shf_zero]
    have hpc2 : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift (Syn.shift p))) := by
      have h0 := Order.shift_le (hpc'.wk (ψ := lt (var 0) (Syn.shift g))); rw [rd_shf_succ, rd_shf_zero, rd_shf_ap1] at h0; exact h0
    have he2 : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (var 0 : PTm (k + 1)) + num 1) :=
      le_congr (.eqRefl _) (succ_eq_add_one' (.eqRefl _)) (Order.succ_le_succ (zero_le _))
    have hg2 : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift g)) := by
      have h0 := Order.shift_le (hg'.wk (ψ := lt (var 0) (Syn.shift g))); rw [rd_shf_succ, rd_shf_zero] at h0; exact h0
    have hgm2 : Δ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift (Syn.shift g)) (Syn.shift (Syn.shift m)) := by
      have h0 := Order.shift_eq (hgm'.wk (ψ := lt (var 0) (Syn.shift g))); rw [shf_rem, rd_shf_zero] at h0; exact h0
    have hm2 : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift m)) := by
      have h0 := Order.shift_le (hm'.wk (ψ := lt (var 0) (Syn.shift g))); rw [rd_shf_succ, rd_shf_zero] at h0; exact h0
    refine agg_le_agg fsInner fsInner _ _ (pw (Syn.shift p) (var 0 + num 1)) hcs1 hcs2 (.impI ?_)
    have ha : (lt (var 0) (Syn.shift (pw (Syn.shift p) (var 0 + num 1))) :: Δ.map Fm.shift) ⊢[PRAAx]
        lt (var 0) (pw (Syn.shift (Syn.shift p)) (Syn.shift (var 0 : PTm (k + 1)) + num 1)) :=
      lt_congr (.eqRefl _) (by rw [shf_pw, shf_add, rd_shf_num]; exact .eqRefl _) Prf.hyp0
    exact le_congr (readFsInner _ _).eqSymm (readFsInner _ _).eqSymm
      (label_le_of_dvd hpc2.wk he2.wk ha hg2.wk hgm2.wk hm2.wk)
  have hsumg := agg_le_agg fsBody fsBody _ _ g hws1 hws2 hrow
  have hmono := agg_mono fsBody (four p K m (monus p (succ zero))) hgle
  exact le_congr (readAgg .total "t" fsBody (readVar _ _)).eqSymm
    (readAgg .total "t" fsBody (readVar _ _)).eqSymm (le_trans hsumg hmono)

/-! ## Step 3: the product-tracked residual scan -/

/-- One step of the product-tracked scan: updates `S` and multiplies `(e, a)` into `P` when charged. -/
abbrev prodStep (p N' e a SP : PTm k) : PTm k :=
  let S := fstT SP
  let P := sndT SP
  let χ := chg p e a S
  pairT (stepS p e a S) (χ * pmul p N' P (fullWord p e a) + monus (succ zero) χ * P)

abbrev prodInBody : PTm 6 := prodStep (var 2) (var 3) (var 4) (var 0) (var 1)

def prodInF : PR 5 := recDef (var 3 : PTm 4) prodInBody

/-- The product-tracked scan over one degree. -/
abbrev prodIn (p N' e SP₀ a : PTm k) : PTm k :=
  app prodInF (Fin.cases a (four p N' e SP₀))

abbrev prodOutBase : PTm 4 := pairT (mkS (var 2) (var 3) zero) (succ zero)

abbrev prodOutStep : PTm 6 := prodIn (var 2) (var 3) (succ (var 0)) (var 1) (pw (var 2) (succ (var 0)))

def prodOutF : PR 5 := recDef prodOutBase prodOutStep

/-- The product-tracked scan over degrees `1, …, t`. -/
abbrev prodOut (p N' d w t : PTm k) : PTm k :=
  app prodOutF (Fin.cases t (four p N' d w))

theorem subst_prodStep {m : Nat} (σ : Fin k → PTm m) (p N' e a SP : PTm k) :
    Syn.subst σ (prodStep p N' e a SP) =
      prodStep (Syn.subst σ p) (Syn.subst σ N') (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ SP) := by
  simp only [prodStep, subst_pairT, ↓subst_stepS, subst_fstT, subst_sndT, chg, labelBit,
    rOf, dOf, subst_app3, subst_app5, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_pmul, subst_fullWord]

theorem subst_prodIn {m : Nat} (σ : Fin k → PTm m) (p N' e SP₀ a : PTm k) :
    Syn.subst σ (prodIn p N' e SP₀ a) =
      prodIn (Syn.subst σ p) (Syn.subst σ N') (Syn.subst σ e) (Syn.subst σ SP₀) (Syn.subst σ a) := by
  simp only [prodIn, subst_counter_app, subst_counter_args]

theorem subst_prodOut {m : Nat} (σ : Fin k → PTm m) (p N' d w t : PTm k) :
    Syn.subst σ (prodOut p N' d w t) =
      prodOut (Syn.subst σ p) (Syn.subst σ N') (Syn.subst σ d) (Syn.subst σ w) (Syn.subst σ t) := by
  simp only [prodOut, subst_counter_app, subst_counter_args]

theorem prodIn_zero (p N' e SP₀ : PTm k) : Γ ⊢[PRAAx] prodIn p N' e SP₀ zero ≐ SP₀ := by
  have h := rec_zero (Γ := Γ) (var 3 : PTm 4) prodInBody (four p N' e SP₀)
  simp only [Syn.subst_var] at h
  exact h

theorem prodIn_succ (p N' e SP₀ a : PTm k) :
    Γ ⊢[PRAAx] prodIn p N' e SP₀ (succ a) ≐ prodStep p N' e a (prodIn p N' e SP₀ a) := by
  have h := rec_succ (Γ := Γ) (var 3 : PTm 4) prodInBody a (four p N' e SP₀)
  simp only [prodInBody, subst_prodStep, Syn.subst_var] at h
  exact h

theorem prodOut_zero (p N' d w : PTm k) :
    Γ ⊢[PRAAx] prodOut p N' d w zero ≐ pairT (mkS d w zero) (succ zero) := by
  have h := rec_zero (Γ := Γ) prodOutBase prodOutStep (four p N' d w)
  simp only [prodOutBase, mkS, subst_pairT, Syn.subst_var, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ] at h
  exact h

theorem prodOut_succ (p N' d w t : PTm k) :
    Γ ⊢[PRAAx] prodOut p N' d w (succ t) ≐
      prodIn p N' (succ t) (prodOut p N' d w t) (pw p (succ t)) := by
  have h := rec_succ (Γ := Γ) prodOutBase prodOutStep t (four p N' d w)
  simp only [prodOutStep, subst_prodIn, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var] at h
  exact h

/-- The first component of `prodIn` matches `ScanState.inAt`. -/
theorem prodIn_fst (p N' e SP₀ a : PTm k) :
    Γ ⊢[PRAAx] fstT (prodIn p N' e SP₀ a) ≐ inAt p e (fstT SP₀) a := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let P : Fm PTm (k + 1) :=
    fstT (prodIn (sh p) (sh N') (sh e) (sh SP₀) (var 0)) ≐ inAt (sh p) (sh e) (fstT (sh SP₀)) (var 0)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, Fm.subst_eq, subst_fstT, ↓subst_prodIn, ↓subst_inAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (congrFstT (prodIn_zero p N' e SP₀)).eqTrans (in_zero p e (fstT SP₀)).eqSymm
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh a) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, Fm.subst_eq, subst_fstT, ↓subst_prodIn, ↓subst_inAt, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    refine (congrFstT (prodIn_succ _ _ _ _ _)).eqTrans ((fst_pair _ _).eqTrans ?_)
    exact (stepS_congr Prf.hyp1).eqTrans (in_succ _ _ _ _).eqSymm
  have h := qfIndUpTo (P := P) a trivial base step
  simp only [P, sh, Fm.subst_eq, subst_fstT, ↓subst_prodIn, ↓subst_inAt, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h
where
  stepS_congr {n : Nat} {Δ : List (Fm PTm n)} {p' e' a' S S' : PTm n}
      (hS : Δ ⊢[PRAAx] S ≐ S') :
      Δ ⊢[PRAAx] stepS p' e' a' S ≐ stepS p' e' a' S' := by
    let P := stepS (Syn.shift p') (Syn.shift e') (Syn.shift a') (var 0) ≐
      stepS (Syn.shift p') (Syn.shift e') (Syn.shift a') (Syn.shift S)
    have h0 : Δ ⊢[PRAAx] P.subst (Syn.inst S) := by
      simpa only [P, Fm.subst_eq, subst_stepS, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        (.eqRefl (stepS p' e' a' S))
    have h1 := Prf.eqSubst1 P hS h0
    simpa only [P, Fm.subst_eq, subst_stepS, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h1.eqSymm

/-- The first component of `prodOut` matches `ScanState.outAt`. -/
theorem prodOut_fst (p N' d w t : PTm k) :
    Γ ⊢[PRAAx] fstT (prodOut p N' d w t) ≐ outAt p d w t := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let P : Fm PTm (k + 1) :=
    fstT (prodOut (sh p) (sh N') (sh d) (sh w) (var 0)) ≐ outAt (sh p) (sh d) (sh w) (var 0)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, Fm.subst_eq, subst_fstT, ↓subst_prodOut, ↓subst_outAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (congrFstT (prodOut_zero p N' d w)).eqTrans ((fst_pair _ _).eqTrans (out_zero p d w).eqSymm)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh t) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, Fm.subst_eq, subst_fstT, ↓subst_prodOut, ↓subst_outAt, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    refine (congrFstT (prodOut_succ _ _ _ _ _)).eqTrans ((prodIn_fst _ _ _ _ _).eqTrans ?_)
    exact (inAt_congr (.eqRefl _) (.eqRefl _) Prf.hyp1 (.eqRefl _)).eqTrans (out_succ _ _ _ _).eqSymm
  have h := qfIndUpTo (P := P) t trivial base step
  simp only [P, sh, Fm.subst_eq, subst_fstT, ↓subst_prodOut, ↓subst_outAt, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h
where
  inAt_congr {n : Nat} {Δ : List (Fm PTm n)} {p' e' S S' a' : PTm n}
      (hp : Δ ⊢[PRAAx] p' ≐ p') (he : Δ ⊢[PRAAx] e' ≐ e') (hS : Δ ⊢[PRAAx] S ≐ S')
      (ha : Δ ⊢[PRAAx] a' ≐ a') :
      Δ ⊢[PRAAx] inAt p' e' S a' ≐ inAt p' e' S' a' :=
    congrApp _ (fun i => Fin.cases ha (fun j => by fin_cases j <;> first | exact hp | exact he | exact hS) i)

/-- The product-tracked invariant: accounting, degree bound on `P`, and `P · residual = X^g − 1`. -/
abbrev prodInv (p N' g SP : PTm k) : Fm PTm k :=
  accInv p g (fstT SP) ⋏ lt (sndT SP) (pw p (succ (cOf (fstT SP)))) ⋏
    (pmul p N' (sndT SP) (fullWord p (rOf (fstT SP)) (dOf (fstT SP))) ≐ fullWord p g (monus p (succ zero)))

theorem subst_prodInv {m : Nat} (σ : Fin k → PTm m) (p N' g SP : PTm k) :
    (prodInv p N' g SP).subst σ =
      prodInv (Syn.subst σ p) (Syn.subst σ N') (Syn.subst σ g) (Syn.subst σ SP) := by
  simp only [prodInv, Fm.subst_and, Fm.subst_eq, ↓subst_accInv, subst_lt, subst_fstT, subst_sndT,
    cOf, rOf, dOf, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    subst_pmul, subst_fullWord, PTm.subst_monus]

theorem prodInv_congr {p N' g SP SP' : PTm k} (h : Γ ⊢[PRAAx] SP ≐ SP')
    (hi : Γ ⊢[PRAAx] prodInv p N' g SP) : Γ ⊢[PRAAx] prodInv p N' g SP' := by
  let P := prodInv (Syn.shift p) (Syn.shift N') (Syn.shift g) (var 0)
  have hS : Γ ⊢[PRAAx] P.subst (Syn.inst SP) := by
    simpa only [P, subst_prodInv, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hi
  simpa only [P, subst_prodInv, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.eqSubst1 P h hS

theorem prod_step_inv {p N' e a g SP : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hgN' : Γ ⊢[PRAAx] lt g N')
    (hinv : Γ ⊢[PRAAx] prodInv p N' g SP) :
    Γ ⊢[PRAAx] prodInv p N' g (prodStep p N' e a SP) := by
  let S := fstT SP; let P := sndT SP; let χ := chg p e a S
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hacc := acc_step hp2 ha hinv.andE₁
  have hr_g : Γ ⊢[PRAAx] le (rOf S) g :=
    le_congr (.eqRefl _) hinv.andE₁.andE₁ (le_add_right _ _)
  have hP := hinv.andE₂.andE₁
  refine .andI (acc_congr (fst_pair _ _).eqSymm hacc.andE₁) (.orE (bit_cases (chg_le_one p e a S)) ?_ ?_)
  · have h0 : ((χ ≐ zero) :: Γ) ⊢[PRAAx] χ ≐ zero := Prf.hyp0
    have hPeq : ((χ ≐ zero) :: Γ) ⊢[PRAAx] sndT (prodStep p N' e a SP) ≐ P :=
      (snd_pair _ _).eqTrans (weighted_select_right h0 ((congrMonus (.eqRefl _) h0).eqTrans (monus_zero _)))
    have hs := step_zero h0
    have hc : ((χ ≐ zero) :: Γ) ⊢[PRAAx] cOf (fstT (prodStep p N' e a SP)) ≐ cOf S :=
      (congrSndT (fst_pair _ _)).eqTrans ((c_mk _ _ _).eqTrans
        ((congrAdd (.eqRefl _) (mul_eq_zero_of_left h0)).eqTrans (add_zero _)))
    have hPlt := lt_congr hPeq.eqSymm (congrAp2 powF (congrSucc hc).eqSymm (.eqRefl p)) hP.wk
    have hr : ((χ ≐ zero) :: Γ) ⊢[PRAAx] rOf (fstT (prodStep p N' e a SP)) ≐ rOf S :=
      (congrFstT (congrFstT (fst_pair _ _))).eqTrans hs.andE₁
    have hD : ((χ ≐ zero) :: Γ) ⊢[PRAAx] dOf (fstT (prodStep p N' e a SP)) ≐ dOf S :=
      (congrSndT (congrFstT (fst_pair _ _))).eqTrans hs.andE₂
    exact .andI hPlt
      ((four_congr mulProg (.eqRefl _) (.eqRefl _) hPeq
        (congrAdd hD (congrMul (.eqRefl _) (congrAp2 powF hr (.eqRefl p))))).eqTrans
        hinv.andE₂.andE₂.wk)
  · have h1 : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] χ ≐ succ zero := Prf.hyp0
    have hPeq : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] sndT (prodStep p N' e a SP) ≐ pmul p N' P (fullWord p e a) :=
      (snd_pair _ _).eqTrans (weighted_select_left h1 ((congrMonus (.eqRefl _) h1).eqTrans (monus_self _)))
    have hs := step_one h1
    have hD : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] _ := hinv.andE₁.andE₂.wk
    have hrN' : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt (rOf S) N' := lt_of_le_of_lt hr_g.wk hgN'.wk
    have w := word_of_divides_at_width hp2.wk ha.wk hD hrN' (labelBit_accepts h1).andE₂
    have hrc : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] rOf S + cOf S ≐ g := hinv.andE₁.andE₁.wk
    have hce : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le (cOf S + e) g :=
      le_congr (add_comm _ _) hrc (Common.add_le_add w.andE₁ (le_refl _))
    have hc : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] cOf (fstT (prodStep p N' e a SP)) ≐ cOf S + e :=
      (congrSndT (fst_pair _ _)).eqTrans ((c_mk _ _ _).eqTrans (congrAdd (.eqRefl _) (mul_eq_of_left_one h1)))
    have hL : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt (fullWord p e a) (pw p (succ e)) :=
      full_lt hp2.wk ha.wk
    have hPlt' : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt (pmul p N' P (fullWord p e a)) (pw p (succ (cOf S + e))) :=
      pmul_low_of_le_succ hp.wk hP.wk hL
        (le_congr (succ_width_sum _ _).eqSymm (.eqRefl _) (le_refl _))
        (le_trans (Order.succ_le_succ hce) hgN'.wk)
    have hPlt := lt_congr hPeq.eqSymm (congrAp2 powF (congrSucc hc).eqSymm (.eqRefl p)) hPlt'
    have hr : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] rOf (fstT (prodStep p N' e a SP)) ≐ monus (rOf S) e :=
      (congrFstT (congrFstT (fst_pair _ _))).eqTrans hs.andE₁
    have hd : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] dOf (fstT (prodStep p N' e a SP)) ≐ qS p e a S :=
      (congrSndT (congrFstT (fst_pair _ _))).eqTrans hs.andE₂
    have hmul : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx]
        pmul p N' (pmul p N' P (fullWord p e a)) (fullWord p (monus (rOf S) e) (qS p e a S)) ≐
          fullWord p g (monus p (succ zero)) :=
      (pmul_assoc p N' _ _ _ hp.wk).eqTrans
        ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) w.andE₂.andE₂).eqTrans hinv.andE₂.andE₂.wk)
    exact .andI hPlt
      ((four_congr mulProg (.eqRefl _) (.eqRefl _) hPeq
        (congrAdd hd (congrMul (.eqRefl _) (congrAp2 powF hr (.eqRefl p))))).eqTrans hmul)

theorem prod_in_inv {p N' e g SP₀ A : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hA : Γ ⊢[PRAAx] le A (pw p e)) (hgN' : Γ ⊢[PRAAx] lt g N')
    (h0 : Γ ⊢[PRAAx] prodInv p N' g SP₀) :
    Γ ⊢[PRAAx] prodInv p N' g (prodIn p N' e SP₀ A) := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let P : Fm PTm (k + 1) := prodInv (sh p) (sh N') (sh g) (prodIn (sh p) (sh N') (sh e) (sh SP₀) (var 0))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, ↓subst_prodInv, ↓subst_prodIn, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact prodInv_congr (prodIn_zero _ _ _ _).eqSymm h0
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift A) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, ↓subst_prodInv, ↓subst_prodIn, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have hAs := Order.shift_le hA; rw [shf_pw] at hAs
    have ha : (lt (var 0) (sh A) :: P :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (pw (sh p) (sh e)) :=
      lt_of_lt_of_le Prf.hyp0 hAs.wk.wk
    exact prodInv_congr (prodIn_succ _ _ _ _ _).eqSymm
      (prod_step_inv (shift_two_le hp2).wk.wk ha (Order.shift_lt hgN').wk.wk Prf.hyp1)
  have h := qfIndAtMost (P := P) (le_refl A) ⟨⟨trivial, trivial⟩, trivial, trivial⟩ base step
  simp only [P, sh, ↓subst_prodInv, ↓subst_prodIn, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

theorem prod_out_inv {p N' g t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g)) (hgN' : Γ ⊢[PRAAx] lt g N') :
    Γ ⊢[PRAAx] prodInv p N' g (prodOut p N' g (monus p (succ zero)) t) := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let Q : Fm PTm (k + 1) :=
    prodInv (sh p) (sh N') (sh g) (prodOut (sh p) (sh N') (sh g) (monus (sh p) (succ zero)) (var 0))
  have base : Γ ⊢[PRAAx] Q.subst (Syn.inst zero) := by
    simp only [Q, sh, ↓subst_prodInv, ↓subst_prodOut, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have h1' : Γ ⊢[PRAAx] lt (succ zero) (pw p (succ zero)) :=
      lt_congr (.eqRefl _) (pw_one p).eqSymm hp2
    refine prodInv_congr (prodOut_zero p N' g (monus p (succ zero))).eqSymm
      (.andI (acc_congr (fst_pair _ _).eqSymm (acc_start hw)) (.andI ?_ ?_))
    · exact lt_congr (snd_pair _ _).eqSymm (congrAp2 powF (congrSucc ((congrSndT (fst_pair _ _)).eqTrans (c_mk _ _ _))).eqSymm (.eqRefl p)) h1'
    · refine (four_congr mulProg (.eqRefl _) (.eqRefl _) (snd_pair _ _)
        (congrAdd ((congrSndT (congrFstT (fst_pair _ _))).eqTrans (d_mk _ _ _))
          (congrMul (.eqRefl _) (congrAp2 powF ((congrFstT (congrFstT (fst_pair _ _))).eqTrans (r_mk _ _ _)) (.eqRefl p))))).eqTrans ?_
      exact pmul_one_left p N' _ hp2 (full_lt_width hp2 hw hgN')
  have step : Q :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh t) ⟶ Q.subst (Syn.repl (succ (var 0))) := by
    simp only [Q, sh, ↓subst_prodInv, ↓subst_prodOut, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI (prodInv_congr (prodOut_succ (sh p) (sh N') (sh g) (monus (sh p) (succ zero)) (var 0)).eqSymm
      (prod_in_inv (shift_two_le hp2).wk.wk (le_refl _) (Order.shift_lt hgN').wk.wk Prf.hyp1))
  have h := qfIndUpTo (P := Q) t ⟨⟨trivial, trivial⟩, trivial, trivial⟩ base step
  simp only [Q, sh, ↓subst_prodInv, ↓subst_prodOut, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## Step 3b: the total charge is at most `factorSum(p, K, g, p ∸ 1)` -/

theorem step_divides_cyc {p e a g SP : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (_he1 : Γ ⊢[PRAAx] le (succ zero) e)
    (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hinv : Γ ⊢[PRAAx] prodInv p (succ (WordField.width (g + g))) g SP)
    (hχ : Γ ⊢[PRAAx] chg p e a (fstT SP) ≐ succ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a g (monus p (succ zero))) ≐ succ zero := by
  let S := fstT SP; let P := sndT SP; let r := rOf S; let D := dOf S; let c := cOf S
  let M := g + g; let N := WordField.width M; let N' := succ N
  let L := fullWord p e a; let Q_D := fullWord p (monus r e) (quotWord (five p e a r D))
  have hp := le_trans le_one_two hp2
  have hD := hinv.andE₁.andE₂
  have hrc : Γ ⊢[PRAAx] r + c ≐ g := hinv.andE₁.andE₁
  have hrg : Γ ⊢[PRAAx] le r g := le_congr (.eqRefl _) hrc (le_add_right _ _)
  have hcg : Γ ⊢[PRAAx] le c g := le_congr (.eqRefl _) hrc (le_add_left _ _)
  have hMN : Γ ⊢[PRAAx] le M N := WordField.fits M
  have hgN : Γ ⊢[PRAAx] lt g N := lt_of_le_of_lt (le_add_right g g) (WordField.Annihilator.room M)
  have hrN' : Γ ⊢[PRAAx] lt r N' := Order.lt_succ_of_le (le_trans hrg (le_of_lt hgN))
  have w := word_of_divides_at_width hp2 ha hD hrN' (labelBit_accepts hχ).andE₂
  have her := w.andE₁
  have heg := le_trans her hrg
  have hQlt := w.andE₂.andE₁
  -- `Z = P · Q_D` satisfies `Z · L = X^g − 1` and `Z < p^(N ∸ e)`.
  have hecre : Γ ⊢[PRAAx] e + (c + monus r e) ≐ g :=
    (add_comm e _).eqTrans ((add_assoc c (monus r e) e).eqTrans
      ((congrAdd (.eqRefl c) ((add_comm _ e).eqTrans (eq_add_of_le her).eqSymm)).eqTrans
        ((add_comm c r).eqTrans hrc)))
  have hNroom : Γ ⊢[PRAAx] le (succ (c + monus r e)) N := by
    have h1 : Γ ⊢[PRAAx] le (succ (c + monus r e)) (succ g) :=
      Order.succ_le_succ (le_congr (.eqRefl _) hecre (le_add_left _ e))
    exact le_trans h1 hgN
  have hZroom : Γ ⊢[PRAAx] le (succ (c + monus r e)) (monus N e) := by
    have hsum : Γ ⊢[PRAAx] e + succ (c + monus r e) ≐ succ g :=
      (add_succ e _).eqTrans (congrSucc hecre)
    have hle : Γ ⊢[PRAAx] le (e + succ (c + monus r e)) N := le_congr hsum.eqSymm (.eqRefl _) hgN
    exact le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le hle).eqTrans (add_assoc _ _ _))).eqSymm
      (le_add_right _ _)
  have hZ := pmul_low_of_le_succ hp hinv.andE₂.andE₁ (full_lt hp2 hQlt)
    (le_congr (succ_width_sum _ _).eqSymm (.eqRefl _) (le_refl _)) hNroom
  have hZlt : Γ ⊢[PRAAx] lt (pmul p N P Q_D) (pw p (monus N e)) :=
    lt_of_lt_of_le hZ (pw_le_pw_exp hp hZroom)
  -- Move `pmul p N' L Q_D = fullWord p r D` and `pmul p N' P (fullWord p r D) = cyc p g` to width `N`.
  have hrFullN : Γ ⊢[PRAAx] lt (fullWord p r D) (pw p N) :=
    full_lt_width hp2 hD (lt_of_le_of_lt hrg hgN)
  have hDsplit : Γ ⊢[PRAAx] pmul p N L Q_D ≐ fullWord p r D :=
    (pmul_shrink hp (le_succ_self N) (lt_congr w.andE₂.andE₂.eqSymm (.eqRefl _) hrFullN)).eqSymm.eqTrans
      w.andE₂.andE₂
  have hcycW : Γ ⊢[PRAAx] lt (fullWord p g (monus p (succ zero))) (pw p N) :=
    full_lt_width hp2 (lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hg1)) hgN
  have hPDcyc : Γ ⊢[PRAAx] pmul p N P (fullWord p r D) ≐ fullWord p g (monus p (succ zero)) :=
    (pmul_shrink hp (le_succ_self N) (lt_congr hinv.andE₂.andE₂.eqSymm (.eqRefl _) hcycW)).eqSymm.eqTrans
      hinv.andE₂.andE₂
  have hZprod : Γ ⊢[PRAAx] pmul p N (pmul p N P Q_D) L ≐ fullWord p g (monus p (succ zero)) :=
    ((pmul_assoc p N P Q_D L hp).eqTrans
      ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) ((pmul_comm _ _ _ _ hp).eqTrans hDsplit)))).eqTrans
      hPDcyc
  have hrmod : Γ ⊢[PRAAx] rmod p N e a (fullWord p g (monus p (succ zero))) ≐ zero :=
    (rmod_congr_arg hZprod.eqSymm).eqTrans
      (red_mul_zero hp2 ha (le_trans (le_trans heg (le_add_right g g)) hMN) hZlt)
  exact WordField.RootDegree.divides_of_rmod hp2 ha hg1 (le_trans heg (le_add_right g g)) (le_add_right g g) hrmod

/-- Lower bound across one degree of the scan, tracking `prodInv` and the packet charge. -/
theorem budget_inner_lower {p K g t A SP₀ : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero)))
    (hA : Γ ⊢[PRAAx] le A (pw p (succ t)))
    (h0 : Γ ⊢[PRAAx] prodInv p (succ (WordField.width (g + g))) g SP₀ ⋏
      le (cOf (fstT SP₀)) (aggAt .total fsBody t (four p K g (monus p (succ zero))))) :
    Γ ⊢[PRAAx] prodInv p (succ (WordField.width (g + g))) g (prodIn p (succ (WordField.width (g + g))) (succ t) SP₀ A) ⋏
      le (cOf (fstT (prodIn p (succ (WordField.width (g + g))) (succ t) SP₀ A)))
        (aggAt .total fsBody t (four p K g (monus p (succ zero))) +
          maskVal (four p K g (monus p (succ zero))) t * (t + num 1) *
            aggAt .total fsInner A (Fin.cases t (four p K g (monus p (succ zero))))) := by
  let N' := succ (WordField.width (g + g))
  let W₀ := four p K g (monus p (succ zero))
  have hgN' : Γ ⊢[PRAAx] lt g N' :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_add_right g g) (WordField.Annihilator.room (g + g))) (le_succ_self _)
  have hinv := prod_in_inv hp2 hA hgN' h0.andE₁
  refine .andI hinv ?_
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let N's : PTm (k + 1) := succ (WordField.width (sh g + sh g))
  let W₀s : Fin 4 → PTm (k + 1) := four (sh p) (sh K) (sh g) (monus (sh p) (succ zero))
  let ws : Fin 5 → PTm (k + 1) := fun l => sh (Fin.cases (motive := fun _ => PTm k) t W₀ l)
  let B₀ : PTm (k + 1) := sh (aggAt .total fsBody t W₀)
  let M₀ : PTm (k + 1) := sh (maskVal W₀ t * (t + num 1))
  let P : Fm PTm (k + 1) :=
    prodInv (sh p) N's (sh g) (prodIn (sh p) N's (sh (succ t)) (sh SP₀) (var 0)) ⋏
      le (cOf (fstT (prodIn (sh p) N's (sh (succ t)) (sh SP₀) (var 0))))
        (B₀ + M₀ * aggAt .total fsInner (var 0) ws)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, N's, B₀, M₀, ws, sh, Fm.subst_and, ↓subst_prodInv, subst_le, cOf, subst_fstT,
      subst_sndT, ↓subst_prodIn, subst_aggAt, PTm.subst_add, PTm.subst_mul, WordField.subst_width,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have hc0 : Γ ⊢[PRAAx] cOf (fstT (prodIn p N' (succ t) SP₀ zero)) ≐ cOf (fstT SP₀) :=
      congrSndT (congrFstT (prodIn_zero p N' (succ t) SP₀))
    have hrhs : Γ ⊢[PRAAx] aggAt .total fsBody t W₀ +
        maskVal W₀ t * (t + num 1) * aggAt .total fsInner zero (Fin.cases t W₀) ≐ aggAt .total fsBody t W₀ :=
      (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) (agg_zero_total fsInner _)).eqTrans (mul_zero _))).eqTrans
        (add_zero _)
    exact .andI (prodInv_congr (prodIn_zero _ _ _ _).eqSymm h0.andE₁)
      (le_congr hc0.eqSymm hrhs.eqSymm h0.andE₂)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh A) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, N's, B₀, M₀, ws, sh, Fm.subst_and, ↓subst_prodInv, subst_le, cOf, subst_fstT,
      subst_sndT, ↓subst_prodIn, subst_aggAt, PTm.subst_add, PTm.subst_mul, WordField.subst_width,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (sh A) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hAs := Order.shift_le hA; rw [shf_pw, shift_succ''] at hAs
    have ha : Δ ⊢[PRAAx] lt (var 0) (pw (sh p) (succ (sh t))) := lt_of_lt_of_le Prf.hyp0 hAs.wk.wk
    have hp2s : Δ ⊢[PRAAx] le (num 2) (sh p) := (shift_two_le hp2).wk.wk
    have hpcs : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode (sh p)) := by
      have h' := Order.shift_le hpc; rw [rd_shf_succ, rd_shf_zero, rd_shf_ap1] at h'; exact h'.wk.wk
    have hg1s : Δ ⊢[PRAAx] le (succ zero) (sh g) := by
      have h' := Order.shift_le hg1; rw [rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have hgps : Δ ⊢[PRAAx] dvd (sh g) (monus (pw (sh p) (sh K)) (succ zero)) := by
      have h' := Order.shift_eq hgp
      rw [shf_rem, rd_shf_monus, shf_pw, rd_shf_succ, rd_shf_zero] at h'
      exact h'.wk.wk
    have hgN's : Δ ⊢[PRAAx] lt (sh g) N's :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_add_right _ _) (WordField.Annihilator.room _)) (le_succ_self _)
    have hws4 : (fun l : Fin 4 => sh (W₀ l)) = W₀s := by
      simp only [W₀, W₀s, sh, shift_four_fun, rd_shf_monus, rd_shf_succ, rd_shf_zero]
    have hws5 : ws = Fin.cases (sh t) W₀s := by
      simp only [ws, W₀, W₀s, sh, shift_cases_four, rd_shf_monus, rd_shf_succ, rd_shf_zero]
    have hM₀eq : M₀ = maskVal W₀s (sh t) * (sh t + num 1) := by
      have hW1 : sh (W₀ 1) = W₀s 1 := congrFun hws4 1
      simp only [M₀, maskVal, leBit, sh, rd_shf_mul, rd_shf_monus, shf_add, rd_shf_num,
        rd_shf_ap2, rd_shf_succ, rd_shf_zero, hW1]
    have hts : sh (succ t) = succ (sh t) := rd_shf_succ t
    let SP := prodIn (sh p) N's (sh (succ t)) (sh SP₀) (var 0)
    have hSPinv : Δ ⊢[PRAAx] prodInv (sh p) N's (sh g) SP := ih.andE₁
    have ha' : Δ ⊢[PRAAx] lt (var 0) (pw (sh p) (sh (succ t))) := by rw [hts]; exact ha
    have hinvNext := prodInv_congr (prodIn_succ _ _ _ _ _).eqSymm (prod_step_inv hp2s ha' hgN's hSPinv)
    have hS : Δ ⊢[PRAAx] cOf (fstT (prodIn (sh p) N's (sh (succ t)) (sh SP₀) (succ (var 0)))) ≐
        cOf (fstT SP) + chg (sh p) (succ (sh t)) (var 0) (fstT SP) * succ (sh t) := by
      rw [← hts]
      exact (congrSndT (congrFstT (prodIn_succ _ _ _ _ _))).eqTrans ((congrSndT (fst_pair _ _)).eqTrans (c_mk _ _ _))
    have hInn : Δ ⊢[PRAAx] aggAt .total fsInner (succ (var 0)) ws ≐
        aggAt .total fsInner (var 0) ws +
          labelBit (sh p) (sh t + num 1) (var 0) (sh g) (monus (sh p) (succ zero)) := by
      rw [hws5]
      exact (agg_sum_succ fsInner (var 0) _).eqTrans (congrAdd (.eqRefl _) (readFsInner (var 0) _))
    have hDist : Δ ⊢[PRAAx] B₀ + M₀ * aggAt .total fsInner (succ (var 0)) ws ≐
        (B₀ + M₀ * aggAt .total fsInner (var 0) ws) +
          maskVal W₀s (sh t) * (sh t + num 1) * labelBit (sh p) (sh t + num 1) (var 0) (sh g) (monus (sh p) (succ zero)) := by
      refine (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) hInn).eqTrans (mul_add _ _ _))).eqTrans ?_
      rw [hM₀eq]; exact (add_assoc _ _ _).eqSymm
    have hterm : Δ ⊢[PRAAx] le (chg (sh p) (succ (sh t)) (var 0) (fstT SP) * succ (sh t))
        (maskVal W₀s (sh t) * (sh t + num 1) * labelBit (sh p) (sh t + num 1) (var 0) (sh g) (monus (sh p) (succ zero))) := by
      refine .orE (bit_cases (chg_le_one (sh p) (succ (sh t)) (var 0) (fstT SP)))
        (le_congr (mul_eq_zero_of_left Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)) ?_
      have h1 : ((chg (sh p) (succ (sh t)) (var 0) (fstT SP) ≐ succ zero) :: Δ) ⊢[PRAAx]
          chg (sh p) (succ (sh t)) (var 0) (fstT SP) ≐ succ zero := Prf.hyp0
      have hdivG := step_divides_cyc hp2s.wk ha.wk (Order.succ_le_succ (zero_le _)) hg1s.wk hSPinv.wk h1
      have hirr := le_antisymm (irred_le_one _ _ _) (labelBit_accepts h1).andE₁
      have he1 : ((chg (sh p) (succ (sh t)) (var 0) (fstT SP) ≐ succ zero) :: Δ) ⊢[PRAAx]
          le (succ zero) (succ (sh t)) := Order.succ_le_succ (zero_le _)
      have fv : _ ⊢[PRAAx] WordField.valid (sh p) (succ (sh t)) (var 0) :=
        .andI hpcs.wk (.andI he1 (.andI ha.wk hirr))
      have hdvdK := dvd_of_divides_cyc fv hg1s.wk hgps.wk hdivG
      have hs1 : ((chg (sh p) (succ (sh t)) (var 0) (fstT SP) ≐ succ zero) :: Δ) ⊢[PRAAx]
          succ (sh t) ≐ sh t + num 1 := succ_eq_add_one' (.eqRefl _)
      have hdvdK1 : _ ⊢[PRAAx] dvd (sh t + num 1) (W₀s 1) :=
        (congrAp2 remF (.eqRefl (sh K)) hs1.eqSymm).eqTrans hdvdK
      have hmask := mask_one_of_dvd (W := W₀s) hdvdK1
      have hlab : _ ⊢[PRAAx] labelBit (sh p) (sh t + num 1) (var 0) (sh g) (monus (sh p) (succ zero)) ≐ succ zero :=
        (congrMul (irred_congr hs1.eqSymm) (divides_congr_e hs1.eqSymm)).eqTrans
          ((congrMul hirr hdivG).eqTrans (one_mul _))
      have heq : _ ⊢[PRAAx] maskVal W₀s (sh t) * (sh t + num 1) *
            labelBit (sh p) (sh t + num 1) (var 0) (sh g) (monus (sh p) (succ zero)) ≐ succ (sh t) :=
        (congrMul ((congrMul hmask hs1.eqSymm).eqTrans (one_mul _)) hlab).eqTrans (Common.mul_one_right _)
      exact le_congr (mul_eq_of_left_one h1).eqSymm heq.eqSymm (le_refl _)
    exact .andI hinvNext (le_congr hS.eqSymm hDist.eqSymm (Common.add_le_add ih.andE₂ hterm))
  have hind := qfIndAtMost (P := P) (le_refl A) ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩ base step
  simp only [P, N's, B₀, M₀, ws, sh, Fm.subst_and, ↓subst_prodInv, subst_le, cOf, subst_fstT,
    subst_sndT, ↓subst_prodIn, subst_aggAt, PTm.subst_add, PTm.subst_mul, WordField.subst_width,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hind
  exact hind.andE₂

/-- At the end of `prodOut`, the total charge is at most `factorSum(p, K, g, p ∸ 1)`. -/
theorem charge_le_factor_sum {p K g : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero))) :
    Γ ⊢[PRAAx] le (cOf (outAt p g (monus p (succ zero)) g))
      (app PacketPolynomial.factorSum (four p K g (monus p (succ zero)))) := by
  let N' := succ (WordField.width (g + g))
  let W₀ := four p K g (monus p (succ zero))
  have hp := le_trans le_one_two hp2
  have hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) := lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hg1)
  have hgN' : Γ ⊢[PRAAx] lt g N' :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_add_right g g) (WordField.Annihilator.room (g + g))) (le_succ_self _)
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let N's : PTm (k + 1) := succ (WordField.width (sh g + sh g))
  let ws : Fin 4 → PTm (k + 1) := fun l => sh (W₀ l)
  let Q : Fm PTm (k + 1) :=
    prodInv (sh p) N's (sh g) (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (var 0)) ⋏
      le (cOf (fstT (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (var 0))))
        (aggAt .total fsBody (var 0) ws)
  have base : Γ ⊢[PRAAx] Q.subst (Syn.inst zero) := by
    simp only [Q, N's, ws, sh, Fm.subst_and, ↓subst_prodInv, subst_le, cOf, subst_fstT, subst_sndT,
      ↓subst_prodOut, subst_aggAt, WordField.subst_width, PTm.subst_add, PTm.subst_monus,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    have hinv0 := prod_out_inv (t := zero) hp2 hw hgN'
    have hc0 : Γ ⊢[PRAAx] cOf (fstT (prodOut p N' g (monus p (succ zero)) zero)) ≐ zero :=
      (congrSndT (congrFstT (prodOut_zero _ _ _ _))).eqTrans ((congrSndT (fst_pair _ _)).eqTrans (c_mk _ _ _))
    exact .andI hinv0 (le_congr hc0.eqSymm (agg_zero_total fsBody _).eqSymm (zero_le _))
  have step : Q :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh g) ⟶ Q.subst (Syn.repl (succ (var 0))) := by
    simp only [Q, N's, ws, sh, Fm.subst_and, ↓subst_prodInv, subst_le, cOf, subst_fstT, subst_sndT,
      ↓subst_prodOut, subst_aggAt, WordField.subst_width, PTm.subst_add, PTm.subst_monus,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (sh g) :: Q :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] Q := Prf.hyp1
    have hp2s : Δ ⊢[PRAAx] le (num 2) (sh p) := (shift_two_le hp2).wk.wk
    have hpcs : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode (sh p)) := by
      have h' := Order.shift_le hpc; rw [rd_shf_succ, rd_shf_zero, rd_shf_ap1] at h'; exact h'.wk.wk
    have hg1s : Δ ⊢[PRAAx] le (succ zero) (sh g) := by
      have h' := Order.shift_le hg1; rw [rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have hgps : Δ ⊢[PRAAx] dvd (sh g) (monus (pw (sh p) (sh K)) (succ zero)) := by
      have h' := Order.shift_eq hgp
      rw [shf_rem, rd_shf_monus, shf_pw, rd_shf_succ, rd_shf_zero] at h'
      exact h'.wk.wk
    have hws4 : ws = four (sh p) (sh K) (sh g) (monus (sh p) (succ zero)) := by
      simp only [ws, W₀, sh, shift_four_fun, rd_shf_monus, rd_shf_succ, rd_shf_zero]
    have hin0 : Δ ⊢[PRAAx] prodInv (sh p) N's (sh g)
          (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (var 0)) ⋏
        le (cOf (fstT (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (var 0))))
          (aggAt .total fsBody (var 0) (four (sh p) (sh K) (sh g) (monus (sh p) (succ zero)))) := by
      rw [← hws4]; exact ih
    have hin := budget_inner_lower hpcs hp2s hg1s hgps (le_refl (pw (sh p) (succ (var 0)))) hin0
    have hSPeq : Δ ⊢[PRAAx] prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (succ (var 0)) ≐
        prodIn (sh p) N's (succ (var 0))
          (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (var 0)) (pw (sh p) (succ (var 0))) :=
      prodOut_succ _ _ _ _ _
    have hs1 : Δ ⊢[PRAAx] succ (var 0 : PTm (k + 1)) ≐ var 0 + num 1 := succ_eq_add_one' (.eqRefl _)
    have hrhs : Δ ⊢[PRAAx] aggAt .total fsBody (var 0) (four (sh p) (sh K) (sh g) (monus (sh p) (succ zero))) +
          maskVal (four (sh p) (sh K) (sh g) (monus (sh p) (succ zero))) (var 0) * (var 0 + num 1) *
            aggAt .total fsInner (pw (sh p) (succ (var 0)))
              (Fin.cases (var 0) (four (sh p) (sh K) (sh g) (monus (sh p) (succ zero)))) ≐
        aggAt .total fsBody (succ (var 0)) ws := by
      rw [hws4]
      exact (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
        (aggAt_bound_congr .total fsInner _ (congrAp2 powF hs1 (.eqRefl (sh p)))))).eqTrans
        ((congrAdd (.eqRefl _) (readFs (var 0) _).eqSymm).eqTrans (agg_sum_succ fsBody (var 0) _).eqSymm)
    exact .andI (prodInv_congr hSPeq.eqSymm hin.andE₁)
      (le_congr (congrSndT (congrFstT hSPeq)).eqSymm hrhs hin.andE₂)
  have hind := qfIndUpTo (P := Q) g ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩ base step
  simp only [Q, N's, ws, sh, Fm.subst_and, ↓subst_prodInv, subst_le, cOf, subst_fstT, subst_sndT,
    ↓subst_prodOut, subst_aggAt, WordField.subst_width, PTm.subst_add, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hind
  exact le_congr (congrSndT (prodOut_fst _ _ _ _ _)) (readAgg .total "t" fsBody (readVar _ _)).eqSymm hind.andE₂

/-! ## Step 3c: divisibility persistence along `prodOut` -/

theorem prod_step_dvd {p e a g e₀ a₀ SP : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (_he₀1 : Γ ⊢[PRAAx] le (succ zero) e₀)
    (ha₀ : Γ ⊢[PRAAx] lt a₀ (pw p e₀)) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (he₀g : Γ ⊢[PRAAx] le e₀ g)
    (hinv : Γ ⊢[PRAAx] prodInv p (succ (WordField.width (g + g))) g SP)
    (hdvd : Γ ⊢[PRAAx] rmod p (WordField.width (g + g)) e₀ a₀ (sndT SP) ≐ zero) :
    Γ ⊢[PRAAx] rmod p (WordField.width (g + g)) e₀ a₀
      (sndT (prodStep p (succ (WordField.width (g + g))) e a SP)) ≐ zero := by
  let M := g + g; let N := WordField.width M; let N' := succ N
  let S := fstT SP; let P := sndT SP; let χ := chg p e a S
  have hp := le_trans le_one_two hp2
  refine .orE (bit_cases (chg_le_one p e a S)) ?_ ?_
  · have h0 : ((χ ≐ zero) :: Γ) ⊢[PRAAx] χ ≐ zero := Prf.hyp0
    have hPeq : ((χ ≐ zero) :: Γ) ⊢[PRAAx] sndT (prodStep p N' e a SP) ≐ P :=
      (snd_pair _ _).eqTrans (weighted_select_right h0 ((congrMonus (.eqRefl _) h0).eqTrans (monus_zero _)))
    exact (rmod_congr_arg hPeq).eqTrans hdvd.wk
  · have h1 : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] χ ≐ succ zero := Prf.hyp0
    have hPeq : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] sndT (prodStep p N' e a SP) ≐ pmul p N' P (fullWord p e a) :=
      (snd_pair _ _).eqTrans (weighted_select_left h1 ((congrMonus (.eqRefl _) h1).eqTrans (monus_self _)))
    have hrc : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] rOf S + cOf S ≐ g := hinv.andE₁.andE₁.wk
    have hrg : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le (rOf S) g := le_congr (.eqRefl _) hrc (le_add_right _ _)
    have hgN : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt g N :=
      lt_of_le_of_lt (le_add_right g g) (WordField.Annihilator.room M)
    have hrN' : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt (rOf S) N' :=
      Order.lt_succ_of_le (le_trans hrg (le_of_lt hgN))
    have w := word_of_divides_at_width hp2.wk ha.wk hinv.andE₁.andE₂.wk hrN' (labelBit_accepts h1).andE₂
    have hce : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le (cOf S + e) g :=
      le_congr (add_comm _ _) hrc (Common.add_le_add w.andE₁ (le_refl _))
    have hP : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt P (pw p (succ (cOf S))) := hinv.andE₂.andE₁.wk
    have hL : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt (fullWord p e a) (pw p (succ e)) := full_lt hp2.wk ha.wk
    have hceN : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le (succ (cOf S + e)) N :=
      le_trans (Order.succ_le_succ hce) hgN
    have hPLlow : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt (pmul p N' P (fullWord p e a)) (pw p (succ (cOf S + e))) :=
      pmul_low_of_le_succ hp.wk hP hL (le_congr (succ_width_sum _ _).eqSymm (.eqRefl _) (le_refl _))
        (le_trans hceN (le_succ_self N))
    have hPN : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] pmul p N' P (fullWord p e a) ≐ pmul p N P (fullWord p e a) :=
      pmul_shrink hp.wk (le_succ_self N) (lt_of_lt_of_le hPLlow (pw_le_pw_exp hp.wk hceN))
    have hsum : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le (e₀ + succ (cOf S) + succ e) N := by
      have heq0 : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] e₀ + succ (cOf S) + succ e ≐ e₀ + succ (succ (cOf S + e)) :=
        (add_assoc _ _ _).eqTrans (congrAdd (.eqRefl e₀) (succ_width_sum (cOf S) e))
      have h1' : _ ⊢[PRAAx] le (e₀ + succ (cOf S) + succ e) (g + succ (succ g)) :=
        le_congr heq0.eqSymm (.eqRefl _)
          (Common.add_le_add he₀g.wk (Order.succ_le_succ (Order.succ_le_succ hce)))
      have hsgM : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le (succ g) M :=
        le_congr ((add_succ g zero).eqTrans (congrSucc (add_zero g))) (.eqRefl _)
          (Common.add_le_add (le_refl g) hg1.wk)
      have h2' : _ ⊢[PRAAx] le (g + succ (succ g)) N :=
        le_trans (Common.add_le_add (le_add_right g g) (Order.succ_le_succ hsgM))
          (le_add_right (M + succ M) M)
      exact le_trans h1' h2'
    have hX : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] lt P (pw p (e₀ + succ (cOf S))) :=
      lt_of_lt_of_le hP (pw_le_pw_exp hp.wk (le_add_left _ e₀))
    have he₀N : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx] le e₀ N :=
      le_trans (le_trans he₀g.wk (le_add_right g g)) (WordField.fits M)
    have hred := red_mul hp2.wk ha₀.wk he₀N hX hL hsum
    have hzero : ((χ ≐ succ zero) :: Γ) ⊢[PRAAx]
        rmod p N e₀ a₀ (pmul p N (rmod p N e₀ a₀ P) (fullWord p e a)) ≐ zero :=
      (rmod_congr_arg ((four_congr mulProg (.eqRefl _) (.eqRefl _) hdvd.wk (.eqRefl _)).eqTrans
        (pmul_zero_left p N _ hp.wk))).eqTrans
        (rmod_low hp2.wk ha₀.wk he₀N (zero_lt_pw hp.wk e₀))
    exact (rmod_congr_arg (hPeq.eqTrans hPN)).eqTrans (hred.eqTrans hzero)

theorem prod_in_dvd {p e g e₀ a₀ SP₀ A₀ A : PTm k}
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (he₀1 : Γ ⊢[PRAAx] le (succ zero) e₀)
    (ha₀ : Γ ⊢[PRAAx] lt a₀ (pw p e₀)) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (he₀g : Γ ⊢[PRAAx] le e₀ g) (hAA : Γ ⊢[PRAAx] le A₀ A) (hApw : Γ ⊢[PRAAx] le A (pw p e))
    (hinv0 : Γ ⊢[PRAAx] prodInv p (succ (WordField.width (g + g))) g
      (prodIn p (succ (WordField.width (g + g))) e SP₀ A₀))
    (hdvd0 : Γ ⊢[PRAAx] rmod p (WordField.width (g + g)) e₀ a₀
      (sndT (prodIn p (succ (WordField.width (g + g))) e SP₀ A₀)) ≐ zero) :
    Γ ⊢[PRAAx] rmod p (WordField.width (g + g)) e₀ a₀
      (sndT (prodIn p (succ (WordField.width (g + g))) e SP₀ A)) ≐ zero := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let Ns : PTm (k + 1) := WordField.width (sh g + sh g)
  let N's : PTm (k + 1) := succ Ns
  let P : Fm PTm (k + 1) :=
    prodInv (sh p) N's (sh g) (prodIn (sh p) N's (sh e) (sh SP₀) (sh A₀ + var 0)) ⋏
      (rmod (sh p) Ns (sh e₀) (sh a₀) (sndT (prodIn (sh p) N's (sh e) (sh SP₀) (sh A₀ + var 0))) ≐ zero)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, Ns, N's, sh, Fm.subst_and, Fm.subst_eq, ↓subst_prodInv, ↓subst_prodIn, subst_rmod,
      subst_sndT, PTm.subst_add, WordField.subst_width, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
    exact .andI (prodInv_congr (prodIn_bound_congr _ _ _ _ (add_zero A₀)).eqSymm hinv0)
      ((rmod_congr_arg (congrSndT (prodIn_bound_congr _ _ _ _ (add_zero A₀)))).eqTrans hdvd0)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh (monus A A₀)) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, Ns, N's, sh, Fm.subst_and, Fm.subst_eq, ↓subst_prodInv, ↓subst_prodIn, subst_rmod,
      subst_sndT, PTm.subst_add, WordField.subst_width, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift, ConciseIPRA.PTm.subst_zero]
    refine .impI ?_
    let Δ := lt (var 0) (sh (monus A A₀)) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hlt0 : Δ ⊢[PRAAx] lt (var 0) (sh (monus A A₀)) := Prf.hyp0
    have hAs : Δ ⊢[PRAAx] lt (sh A₀ + var 0) (pw (sh p) (sh e)) := by
      have h2 := Order.shift_le hApw; rw [shf_pw] at h2
      have h3 := Order.shift_eq (eq_add_of_le hAA).eqSymm; rw [shf_add, rd_shf_monus] at h3
      have hlt' : Δ ⊢[PRAAx] lt (var 0) (monus (sh A) (sh A₀)) := by
        have h' : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (monus A A₀)) := hlt0
        rw [rd_shf_monus] at h'; exact h'
      exact lt_of_lt_of_le (le_congr (add_succ (sh A₀) (var 0)) h3.wk.wk
        (Common.add_le_add (le_refl (sh A₀)) hlt')) h2.wk.wk
    have hp2s : Δ ⊢[PRAAx] le (num 2) (sh p) := (shift_two_le hp2).wk.wk
    have he₀1s : Δ ⊢[PRAAx] le (succ zero) (sh e₀) := by
      have h' := Order.shift_le he₀1; rw [rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have ha₀s : Δ ⊢[PRAAx] lt (sh a₀) (pw (sh p) (sh e₀)) := (shift_lt_pw ha₀).wk.wk
    have hg1s : Δ ⊢[PRAAx] le (succ zero) (sh g) := by
      have h' := Order.shift_le hg1; rw [rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have he₀gs : Δ ⊢[PRAAx] le (sh e₀) (sh g) := (Order.shift_le he₀g).wk.wk
    have hgN's : Δ ⊢[PRAAx] lt (sh g) N's :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_add_right _ _) (WordField.Annihilator.room _)) (le_succ_self _)
    have hSPeq : Δ ⊢[PRAAx] prodIn (sh p) N's (sh e) (sh SP₀) (sh A₀ + succ (var 0)) ≐
        prodStep (sh p) N's (sh e) (sh A₀ + var 0)
          (prodIn (sh p) N's (sh e) (sh SP₀) (sh A₀ + var 0)) :=
      (prodIn_bound_congr _ _ _ _ (add_succ _ _)).eqTrans (prodIn_succ _ _ _ _ _)
    have hdvdNext := prod_step_dvd hp2s hAs he₀1s ha₀s hg1s he₀gs ih.andE₁ ih.andE₂
    refine .andI (prodInv_congr hSPeq.eqSymm (prod_step_inv hp2s hAs hgN's ih.andE₁)) ?_
    exact (rmod_congr_arg (congrSndT hSPeq)).eqTrans hdvdNext
  have hind := qfIndUpTo (P := P) (monus A A₀) ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩ base step
  simp only [P, Ns, N's, sh, Fm.subst_and, Fm.subst_eq, ↓subst_prodInv, ↓subst_prodIn, subst_rmod,
    subst_sndT, PTm.subst_add, WordField.subst_width, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hind
  exact (rmod_congr_arg (congrSndT (prodIn_bound_congr _ _ _ _ (eq_add_of_le hAA)))).eqTrans hind.andE₂
where
  prodIn_bound_congr {n : Nat} {Δ : List (Fm PTm n)} (p' N'' e' SP' : PTm n) {a b : PTm n}
      (h : Δ ⊢[PRAAx] a ≐ b) : Δ ⊢[PRAAx] prodIn p' N'' e' SP' a ≐ prodIn p' N'' e' SP' b :=
    congrApp _ (fun i => Fin.cases h (fun _ => .eqRefl _) i)

theorem prod_out_dvd {p g e₀ a₀ t₀ : PTm k}
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g))
    (he₀1 : Γ ⊢[PRAAx] le (succ zero) e₀) (ha₀ : Γ ⊢[PRAAx] lt a₀ (pw p e₀))
    (hg1 : Γ ⊢[PRAAx] le (succ zero) g) (he₀g : Γ ⊢[PRAAx] le e₀ g)
    (htg : Γ ⊢[PRAAx] le t₀ g)
    (hdvd0 : Γ ⊢[PRAAx] rmod p (WordField.width (g + g)) e₀ a₀
      (sndT (prodOut p (succ (WordField.width (g + g))) g (monus p (succ zero)) t₀)) ≐ zero) :
    Γ ⊢[PRAAx] rmod p (WordField.width (g + g)) e₀ a₀
      (sndT (prodOut p (succ (WordField.width (g + g))) g (monus p (succ zero)) g)) ≐ zero := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let Ns : PTm (k + 1) := WordField.width (sh g + sh g)
  let N's : PTm (k + 1) := succ Ns
  let Q : Fm PTm (k + 1) :=
    rmod (sh p) Ns (sh e₀) (sh a₀)
      (sndT (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (sh t₀ + var 0))) ≐ zero
  have base : Γ ⊢[PRAAx] Q.subst (Syn.inst zero) := by
    simp only [Q, Ns, N's, sh, Fm.subst_eq, subst_rmod, subst_sndT, ↓subst_prodOut, PTm.subst_monus,
      PTm.subst_add, WordField.subst_width, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact (rmod_congr_arg (congrSndT (prodOut_bound_congr _ _ _ _ (add_zero t₀)))).eqTrans hdvd0
  have step : Q :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh (monus g t₀)) ⟶ Q.subst (Syn.repl (succ (var 0))) := by
    simp only [Q, Ns, N's, sh, Fm.subst_eq, subst_rmod, subst_sndT, ↓subst_prodOut, PTm.subst_monus,
      PTm.subst_add, WordField.subst_width, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (sh (monus g t₀)) :: Q :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] Q := Prf.hyp1
    have hp2s : Δ ⊢[PRAAx] le (num 2) (sh p) := (shift_two_le hp2).wk.wk
    have hws : Δ ⊢[PRAAx] lt (monus (sh p) (succ zero)) (pw (sh p) (sh g)) := by
      have h' := shift_lt_pw hw; rw [rd_shf_monus, rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have he₀1s : Δ ⊢[PRAAx] le (succ zero) (sh e₀) := by
      have h' := Order.shift_le he₀1; rw [rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have ha₀s : Δ ⊢[PRAAx] lt (sh a₀) (pw (sh p) (sh e₀)) := (shift_lt_pw ha₀).wk.wk
    have hg1s : Δ ⊢[PRAAx] le (succ zero) (sh g) := by
      have h' := Order.shift_le hg1; rw [rd_shf_succ, rd_shf_zero] at h'; exact h'.wk.wk
    have he₀gs : Δ ⊢[PRAAx] le (sh e₀) (sh g) := (Order.shift_le he₀g).wk.wk
    have hgN's : Δ ⊢[PRAAx] lt (sh g) N's :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_add_right _ _) (WordField.Annihilator.room _)) (le_succ_self _)
    have hinvW : Δ ⊢[PRAAx] prodInv (sh p) N's (sh g)
        (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (sh t₀ + var 0)) :=
      prod_out_inv hp2s hws hgN's
    have hinv0 : Δ ⊢[PRAAx] prodInv (sh p) N's (sh g)
        (prodIn (sh p) N's (succ (sh t₀ + var 0))
          (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (sh t₀ + var 0)) zero) :=
      prodInv_congr (prodIn_zero _ _ _ _).eqSymm hinvW
    have hdvdW : Δ ⊢[PRAAx] rmod (sh p) Ns (sh e₀) (sh a₀)
        (sndT (prodIn (sh p) N's (succ (sh t₀ + var 0))
          (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (sh t₀ + var 0)) zero)) ≐ zero :=
      (rmod_congr_arg (congrSndT (prodIn_zero _ _ _ _))).eqTrans ih
    have hstep := prod_in_dvd hp2s he₀1s ha₀s hg1s he₀gs (zero_le _) (le_refl _) hinv0 hdvdW
    have hSPeq : Δ ⊢[PRAAx] prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (sh t₀ + succ (var 0)) ≐
        prodIn (sh p) N's (succ (sh t₀ + var 0))
          (prodOut (sh p) N's (sh g) (monus (sh p) (succ zero)) (sh t₀ + var 0))
          (pw (sh p) (succ (sh t₀ + var 0))) :=
      (prodOut_bound_congr _ _ _ _ (add_succ _ _)).eqTrans (prodOut_succ _ _ _ _ _)
    exact (rmod_congr_arg (congrSndT hSPeq)).eqTrans hstep
  have hind := qfIndUpTo (P := Q) (monus g t₀) trivial base step
  simp only [Q, Ns, N's, sh, Fm.subst_eq, subst_rmod, subst_sndT, ↓subst_prodOut, PTm.subst_monus,
    PTm.subst_add, WordField.subst_width, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hind
  exact (rmod_congr_arg (congrSndT (prodOut_bound_congr _ _ _ _ (eq_add_of_le htg)))).eqTrans hind
where
  prodOut_bound_congr {n : Nat} {Δ : List (Fm PTm n)} (p' N'' d' w' : PTm n) {a b : PTm n}
      (h : Δ ⊢[PRAAx] a ≐ b) : Δ ⊢[PRAAx] prodOut p' N'' d' w' a ≐ prodOut p' N'' d' w' b :=
    congrApp _ (fun i => Fin.cases h (fun _ => .eqRefl _) i)

/-! ## Step 3d: the final residual vanishes -/

/-- If `1 ≤ g ∣ p^K − 1`, the residual scan on `X^g − 1` leaves degree `0`. -/
theorem final_residual_zero {p K g : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hK : Γ ⊢[PRAAx] le (succ zero) K)
    (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero))) :
    Γ ⊢[PRAAx] rOf (outAt p g (monus p (succ zero)) g) ≐ zero := by
  let M := g + g; let N := WordField.width M; let N' := succ N
  let SP_end := prodOut p N' g (monus p (succ zero)) g
  let S_end := fstT SP_end; let P_end := sndT SP_end
  let r := rOf S_end; let D := dOf S_end; let c := cOf S_end
  have hp := le_trans le_one_two hp2
  have hpr : Γ ⊢[PRAAx] Primes.prime p := prime_of_test hpc
  have hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) := lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hg1)
  have hgN : Γ ⊢[PRAAx] lt g N := lt_of_le_of_lt (le_add_right g g) (WordField.Annihilator.room M)
  have hgN' : Γ ⊢[PRAAx] lt g N' := lt_of_lt_of_le hgN (le_succ_self N)
  have hinv_end : Γ ⊢[PRAAx] prodInv p N' g SP_end := prod_out_inv hp2 hw hgN'
  have hS_eq : Γ ⊢[PRAAx] S_end ≐ outAt p g (monus p (succ zero)) g := prodOut_fst p N' g (monus p (succ zero)) g
  have hr_eq : Γ ⊢[PRAAx] r ≐ rOf (outAt p g (monus p (succ zero)) g) := congrFstT (congrFstT hS_eq)
  refine .orE (zero_or_succ r) (hr_eq.wk.eqSymm.eqTrans Prf.hyp0) ?_
  -- Suppose `r ≥ 1`, and select an irreducible factor `(e₀, a₀)` of `(r, D)`.
  let Δ := (r ≐ succ (pred r)) :: Γ
  have hr1 : Δ ⊢[PRAAx] le (succ zero) r := Order.zero_lt_of_eq_succ Prf.hyp0
  have hD : Δ ⊢[PRAAx] lt D (pw p r) := hinv_end.andE₁.andE₂.wk
  have hring : Δ ⊢[PRAAx] WordField.Annihilator.ring p r D := .andI hp2.wk (.andI hr1 hD)
  have honeMem : Δ ⊢[PRAAx] WordField.member p r (succ zero) :=
    .andI (lt_of_lt_of_le hp2.wk (le_base_pw hr1)) (.impI (succ_ne_zero' _ Prf.hyp0))
  let e₀ := WordField.Annihilator.degree p r D (succ zero)
  let a₀ := WordField.Annihilator.lowerWord p r D (succ zero)
  have s₀ := WordField.Annihilator.least_spec hring hpr.wk honeMem
  have f₀ := WordField.Annihilator.field hring hpr.wk honeMem
  have he₀1 : Δ ⊢[PRAAx] le (succ zero) e₀ := s₀.andE₂.andE₁
  have he₀r : Δ ⊢[PRAAx] le e₀ r := s₀.andE₂.andE₂.andE₁
  have ha₀ : Δ ⊢[PRAAx] lt a₀ (pw p e₀) := f₀.andE₂.andE₂.andE₁
  have hirr₀ : Δ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e₀ a₀)) := by
    have h' := f₀.andE₂.andE₂.andE₂
    change Δ ⊢[PRAAx] app PacketPolynomial.irred (three p e₀ a₀) ≐ succ zero at h'
    exact le_congr (.eqRefl _) h'.eqSymm (le_refl _)
  have hrc : Δ ⊢[PRAAx] r + c ≐ g := hinv_end.andE₁.andE₁.wk
  have hrg : Δ ⊢[PRAAx] le r g := le_congr (.eqRefl _) hrc (le_add_right _ _)
  have he₀g : Δ ⊢[PRAAx] le e₀ g := le_trans he₀r hrg
  have hcg : Δ ⊢[PRAAx] le c g := le_congr (.eqRefl _) hrc (le_add_left _ _)
  -- `(e₀, a₀)` divides `(r, D)`.
  have hmod₀ := WordField.Annihilator.divides_modulus s₀
  have hQDr := monic_quotient_mul_of_rmod_zero hp2.wk ha₀ hD he₀r (WordField.Annihilator.room r) hmod₀
  have hdivr : Δ ⊢[PRAAx] app PacketPolynomial.divides (five p e₀ a₀ r D) ≐ succ zero :=
    divides_of_word hp2.wk ha₀ (rem_pw_lt hp.wk) hD he₀r (WordField.Annihilator.room r)
      ((pmul_comm _ _ _ _ hp.wk).eqTrans hQDr)
  -- Hence `(e₀, a₀)` divides `X^g − 1`.
  let L₀ := fullWord p e₀ a₀
  let q_D := quotWord (five p e₀ a₀ r D)
  let Q_D := fullWord p (monus r e₀) q_D
  have hrN' : Δ ⊢[PRAAx] lt r N' := Order.lt_succ_of_le (le_trans hrg (le_of_lt hgN.wk))
  have wD := word_of_divides_at_width hp2.wk ha₀ hD hrN' hdivr
  have hq_D_lt : Δ ⊢[PRAAx] lt q_D (pw p (monus r e₀)) := wD.andE₂.andE₁
  have hQD_lt : Δ ⊢[PRAAx] lt Q_D (pw p (succ (monus r e₀))) := full_lt hp2.wk hq_D_lt
  have hdivG : Δ ⊢[PRAAx] app PacketPolynomial.divides (five p e₀ a₀ g (monus p (succ zero))) ≐ succ zero := by
    have hQD_eq : Δ ⊢[PRAAx] pmul p N' L₀ Q_D ≐ fullWord p r D := wD.andE₂.andE₂
    have hecre : Δ ⊢[PRAAx] e₀ + (c + monus r e₀) ≐ g :=
      (add_comm e₀ _).eqTrans ((add_assoc c (monus r e₀) e₀).eqTrans
        ((congrAdd (.eqRefl c) ((add_comm _ e₀).eqTrans (eq_add_of_le he₀r).eqSymm)).eqTrans
          ((add_comm c r).eqTrans hrc)))
    have hNroom : Δ ⊢[PRAAx] le (succ (c + monus r e₀)) N :=
      le_trans (Order.succ_le_succ (le_congr (.eqRefl _) hecre (le_add_left _ e₀))) hgN.wk
    have hZroom : Δ ⊢[PRAAx] le (succ (c + monus r e₀)) (monus N e₀) := by
      have hsum : Δ ⊢[PRAAx] e₀ + succ (c + monus r e₀) ≐ succ g := (add_succ e₀ _).eqTrans (congrSucc hecre)
      have hle : Δ ⊢[PRAAx] le (e₀ + succ (c + monus r e₀)) N := le_congr hsum.eqSymm (.eqRefl _) hgN.wk
      exact le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le hle).eqTrans (add_assoc _ _ _))).eqSymm
        (le_add_right _ _)
    have hZ := pmul_low_of_le_succ hp.wk hinv_end.andE₂.andE₁.wk hQD_lt
      (le_congr (succ_width_sum _ _).eqSymm (.eqRefl _) (le_refl _)) hNroom
    have hrFullN : Δ ⊢[PRAAx] lt (fullWord p r D) (pw p N) := full_lt_width hp2.wk hD (lt_of_le_of_lt hrg hgN.wk)
    have hDsplit : Δ ⊢[PRAAx] pmul p N L₀ Q_D ≐ fullWord p r D :=
      (pmul_shrink hp.wk (le_succ_self N) (lt_congr hQD_eq.eqSymm (.eqRefl _) hrFullN)).eqSymm.eqTrans hQD_eq
    have hcycW : Δ ⊢[PRAAx] lt (fullWord p g (monus p (succ zero))) (pw p N) :=
      full_lt_width hp2.wk (lt_of_lt_of_le (pred_word_lt hp.wk) (le_base_pw hg1.wk)) hgN.wk
    have hPDcyc : Δ ⊢[PRAAx] pmul p N P_end (fullWord p r D) ≐ fullWord p g (monus p (succ zero)) :=
      (pmul_shrink hp.wk (le_succ_self N)
        (lt_congr hinv_end.andE₂.andE₂.wk.eqSymm (.eqRefl _) hcycW)).eqSymm.eqTrans hinv_end.andE₂.andE₂.wk
    have hZprod : Δ ⊢[PRAAx] pmul p N (pmul p N P_end Q_D) L₀ ≐ fullWord p g (monus p (succ zero)) :=
      ((pmul_assoc p N P_end Q_D L₀ hp.wk).eqTrans
        (four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) ((pmul_comm _ _ _ _ hp.wk).eqTrans hDsplit))).eqTrans
        hPDcyc
    have hrmod := (rmod_congr_arg hZprod.eqSymm).eqTrans
      (red_mul_zero hp2.wk ha₀ (le_trans (le_trans he₀g (le_add_right g g)) (WordField.fits M))
        (lt_of_lt_of_le hZ (pw_le_pw_exp hp.wk hZroom)))
    exact WordField.RootDegree.divides_of_rmod hp2.wk ha₀ hg1.wk
      (le_trans he₀g (le_add_right g g)) (le_add_right g g) hrmod
  -- By `ScanSurvival.surv_outer`, `(e₀, a₀)` survived up to its own scan step and was charged.
  have he₀pos := Common.pos_of_one_le he₀1
  have ha₀' : Δ ⊢[PRAAx] lt a₀ (pw p (succ (pred e₀))) :=
    lt_congr (.eqRefl _) (congrAp2 powF he₀pos (.eqRefl p)) ha₀
  have hirr₀' : Δ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p (succ (pred e₀)) a₀)) :=
    le_congr (.eqRefl _) (irred_congr he₀pos) hirr₀
  have hdivG' : Δ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ (pred e₀)) a₀ g (monus p (succ zero))) ≐ succ zero :=
    (divides_congr_e he₀pos.eqSymm).eqTrans hdivG
  have hsurv := surv_outer hp2.wk hpc.wk hw.wk ha₀' hirr₀' hdivG'
  let SP_at := prodIn p N' e₀ (prodOut p N' g (monus p (succ zero)) (pred e₀)) a₀
  have hSP_fst : Δ ⊢[PRAAx] fstT SP_at ≐
      inAt p (succ (pred e₀)) (outAt p g (monus p (succ zero)) (pred e₀)) a₀ :=
    (prodIn_fst _ _ _ _ _).eqTrans
      (congrApp _ (fun i => Fin.cases (.eqRefl _)
        (fun j => by fin_cases j <;> first | exact .eqRefl _ | exact he₀pos | exact prodOut_fst _ _ _ _ _) i))
  have hdiv_at : Δ ⊢[PRAAx] app PacketPolynomial.divides (five p e₀ a₀ (rOf (fstT SP_at)) (dOf (fstT SP_at))) ≐ succ zero :=
    (divides_congr_e he₀pos.eqSymm).eqSymm.eqTrans
      ((divR_congr (congrFstT (congrFstT hSP_fst)) (congrSndT (congrFstT hSP_fst))).eqTrans hsurv.andE₂)
  have hirr0_eq : Δ ⊢[PRAAx] app PacketPolynomial.irred (three p e₀ a₀) ≐ succ zero := f₀.andE₂.andE₂.andE₂
  have hχ_at : Δ ⊢[PRAAx] chg p e₀ a₀ (fstT SP_at) ≐ succ zero :=
    (congrMul hirr0_eq hdiv_at).eqTrans (one_mul _)
  -- Right after charging `(e₀, a₀)`, `sndT SP_after` is divisible by `L₀`.
  let SP_after := prodIn p N' e₀ (prodOut p N' g (monus p (succ zero)) (pred e₀)) (succ a₀)
  have hinv_at : Δ ⊢[PRAAx] prodInv p N' g SP_at :=
    prod_in_inv hp2.wk (le_of_lt ha₀) hgN'.wk (prod_out_inv hp2.wk hw.wk hgN'.wk)
  have hinv_after : Δ ⊢[PRAAx] prodInv p N' g SP_after :=
    prod_in_inv hp2.wk ha₀ hgN'.wk (prod_out_inv hp2.wk hw.wk hgN'.wk)
  have hPafter_eq : Δ ⊢[PRAAx] sndT SP_after ≐ pmul p N' (sndT SP_at) L₀ :=
    (congrSndT (prodIn_succ _ _ _ _ _)).eqTrans
      ((snd_pair _ _).eqTrans (weighted_select_left hχ_at ((congrMonus (.eqRefl _) hχ_at).eqTrans (monus_self _))))
  have hca_g : Δ ⊢[PRAAx] le (cOf (fstT SP_after)) g :=
    le_congr (.eqRefl _) hinv_after.andE₁.andE₁ (le_add_left _ _)
  have hPafter_ltN : Δ ⊢[PRAAx] lt (pmul p N' (sndT SP_at) L₀) (pw p N) :=
    lt_of_lt_of_le (lt_congr hPafter_eq (.eqRefl _) hinv_after.andE₂.andE₁)
      (pw_le_pw_exp hp.wk (le_trans (Order.succ_le_succ hca_g) hgN.wk))
  have hPat_lt_sub : Δ ⊢[PRAAx] lt (sndT SP_at) (pw p (monus N e₀)) := by
    have h1 : Δ ⊢[PRAAx] le (cOf (fstT SP_at)) g :=
      le_congr (.eqRefl _) hinv_at.andE₁.andE₁ (le_add_left _ _)
    have h2 : Δ ⊢[PRAAx] le (e₀ + succ (cOf (fstT SP_at))) N := by
      have h' := Common.add_le_add he₀g (Order.succ_le_succ h1)
      have hNroom : Δ ⊢[PRAAx] le (g + succ g) N :=
        le_trans (Common.add_le_add (le_add_right g g) (Order.succ_le_succ (le_add_right g g)))
          (le_add_right (M + succ M) M)
      exact le_trans h' hNroom
    have h3 : Δ ⊢[PRAAx] le (succ (cOf (fstT SP_at))) (monus N e₀) :=
      le_congr (.eqRefl _) (Common.monus_of_eq ((eq_add_of_le h2).eqTrans (add_assoc _ _ _))).eqSymm (le_add_right _ _)
    exact lt_of_lt_of_le hinv_at.andE₂.andE₁ (pw_le_pw_exp hp.wk h3)
  have hdvd_after : Δ ⊢[PRAAx] rmod p N e₀ a₀ (sndT SP_after) ≐ zero :=
    (rmod_congr_arg (hPafter_eq.eqTrans (pmul_shrink hp.wk (le_succ_self N) hPafter_ltN))).eqTrans
      (red_mul_zero hp2.wk ha₀ (le_trans (le_trans he₀g (le_add_right g g)) (WordField.fits M)) hPat_lt_sub)
  -- Persistence across the remaining steps of `prodIn` and `prodOut` gives `L₀ ∣ P_end`.
  have hdvd_row : Δ ⊢[PRAAx] rmod p N e₀ a₀
      (sndT (prodOut p N' g (monus p (succ zero)) e₀)) ≐ zero := by
    have hrowEq : Δ ⊢[PRAAx] prodOut p N' g (monus p (succ zero)) e₀ ≐
        prodIn p N' e₀ (prodOut p N' g (monus p (succ zero)) (pred e₀)) (pw p e₀) :=
      (congrApp _ (fun i => Fin.cases he₀pos (fun _ => .eqRefl _) i)).eqTrans
        ((prodOut_succ _ _ _ _ _).eqTrans
          (congrApp _ (fun i => Fin.cases (congrAp2 powF he₀pos.eqSymm (.eqRefl p))
            (fun j => by fin_cases j <;> first | exact .eqRefl _ | exact he₀pos.eqSymm) i)))
    have hdvd_in := prod_in_dvd hp2.wk he₀1 ha₀ hg1.wk he₀g ha₀ (le_refl _) hinv_after hdvd_after
    exact (rmod_congr_arg (congrSndT hrowEq)).eqTrans hdvd_in
  have hdvd_end : Δ ⊢[PRAAx] rmod p N e₀ a₀ P_end ≐ zero :=
    prod_out_dvd hp2.wk hw.wk he₀1 ha₀ hg1.wk he₀g he₀g hdvd_row
  -- Deduce `e₀ ≤ c`: otherwise `P_end < pw p e₀` forces `P_end = 0`, contradicting `P_end · D = cyc p g ≠ 0`.
  have he₀c : Δ ⊢[PRAAx] le e₀ c := by
    refine .orE (lt_or_le c e₀) ?_ Prf.hyp0
    have hlt : (lt c e₀ :: Δ) ⊢[PRAAx] lt c e₀ := Prf.hyp0
    have hPe_lt : (lt c e₀ :: Δ) ⊢[PRAAx] lt P_end (pw p e₀) :=
      lt_of_lt_of_le hinv_end.andE₂.andE₁.wk.wk (pw_le_pw_exp hp.wk.wk hlt)
    have hPe_zero : (lt c e₀ :: Δ) ⊢[PRAAx] P_end ≐ zero :=
      (rmod_low hp2.wk.wk ha₀.wk (le_trans (le_trans he₀g.wk (le_add_right g g)) (WordField.fits M)) hPe_lt).eqSymm.eqTrans
        hdvd_end.wk
    have hcyc0 : (lt c e₀ :: Δ) ⊢[PRAAx] fullWord p g (monus p (succ zero)) ≐ zero :=
      hinv_end.andE₂.andE₂.wk.wk.eqSymm.eqTrans
        ((four_congr mulProg (.eqRefl _) (.eqRefl _) hPe_zero (.eqRefl _)).eqTrans (pmul_zero_left p N' _ hp.wk.wk))
    exact .botE _ ((WordField.Annihilator.monic_ne hp.wk.wk g (monus p (succ zero))).impE hcyc0)
  -- Combine `P_end = Q_P · L₀` and `D = L₀ · Q_D` to contradict `Algebra.FiniteFields.not_sq_dvd_cyc`.
  let Q_P := qmod p N e₀ a₀ P_end
  let B := pmul p N' Q_P Q_D
  have hPN : Δ ⊢[PRAAx] lt P_end (pw p N) :=
    lt_of_lt_of_le hinv_end.andE₂.andE₁.wk (pw_le_pw_exp hp.wk (le_trans (Order.succ_le_succ hcg) hgN.wk))
  have hc_sum : Δ ⊢[PRAAx] succ c ≐ e₀ + succ (monus c e₀) :=
    (congrSucc (eq_add_of_le he₀c)).eqTrans (add_succ _ _).eqSymm
  have hceN : Δ ⊢[PRAAx] le (e₀ + succ (monus c e₀)) N :=
    le_congr hc_sum (.eqRefl _) (le_trans (Order.succ_le_succ hcg) hgN.wk)
  have hQP_lt : Δ ⊢[PRAAx] lt Q_P (pw p (succ (monus c e₀))) :=
    qmod_small hp2.wk ha₀ (le_trans (le_trans he₀g (le_add_right g g)) (WordField.fits M))
      hceN (lt_congr (.eqRefl _) (congrAp2 powF hc_sum (.eqRefl p)) hinv_end.andE₂.andE₁.wk)
  have hcr_sub : Δ ⊢[PRAAx] le (succ (monus c e₀) + succ (monus r e₀)) g := by
    have ec : Δ ⊢[PRAAx] c ≐ pred e₀ + succ (monus c e₀) :=
      (eq_add_of_le he₀c).eqTrans ((congrAdd he₀pos (.eqRefl _)).eqTrans
        ((succ_add (pred e₀) (monus c e₀)).eqTrans (add_succ _ _).eqSymm))
    have er : Δ ⊢[PRAAx] r ≐ pred e₀ + succ (monus r e₀) :=
      (eq_add_of_le he₀r).eqTrans ((congrAdd he₀pos (.eqRefl _)).eqTrans
        ((succ_add (pred e₀) (monus r e₀)).eqTrans (add_succ _ _).eqSymm))
    have esum : Δ ⊢[PRAAx] succ (monus c e₀) + succ (monus r e₀) + (pred e₀ + pred e₀) ≐ g := by
      have hrcc : Δ ⊢[PRAAx] c + r ≐ g := (add_comm c r).eqTrans hrc
      have e1 : Δ ⊢[PRAAx] (pred e₀ + succ (monus c e₀)) + (pred e₀ + succ (monus r e₀)) ≐ g :=
        (congrAdd ec.eqSymm er.eqSymm).eqTrans hrcc
      have erearr : Δ ⊢[PRAAx] succ (monus c e₀) + succ (monus r e₀) + (pred e₀ + pred e₀) ≐
          (pred e₀ + succ (monus c e₀)) + (pred e₀ + succ (monus r e₀)) := by
        ipra_ring
      exact erearr.eqTrans e1
    exact le_congr (.eqRefl _) esum (le_add_right _ _)
  have hB : Δ ⊢[PRAAx] lt B (pw p g) :=
    lt_of_lt_of_le (pmul_low hp.wk hQP_lt hQD_lt (le_trans hcr_sub (le_of_lt hgN'.wk)))
      (pw_le_pw_exp hp.wk hcr_sub)
  have hPe_fac : Δ ⊢[PRAAx] pmul p N' Q_P L₀ ≐ P_end := by
    have hL₀_lt : Δ ⊢[PRAAx] lt L₀ (pw p (succ e₀)) := full_lt hp2.wk ha₀
    have huv_sum : Δ ⊢[PRAAx] succ (monus c e₀) + succ e₀ ≐ succ (succ c) :=
      (succ_width_sum _ _).eqTrans (congrSucc (congrSucc ((add_comm _ _).eqTrans (eq_add_of_le he₀c).eqSymm)))
    have hQP_L_ltN : Δ ⊢[PRAAx] lt (pmul p N' Q_P L₀) (pw p N) :=
      pmul_low_of_le_succ hp.wk hQP_lt hL₀_lt
        (le_congr huv_sum.eqSymm (.eqRefl _) (Order.succ_le_succ (le_trans (Order.succ_le_succ hcg) hgN.wk)))
        (le_succ_self N)
    exact (pmul_shrink hp.wk (le_succ_self N) hQP_L_ltN).eqTrans
      (qmod_mul_of_rmod_zero hp2.wk ha₀ (le_trans (le_trans he₀g (le_add_right g g)) (WordField.fits M)) hPN hdvd_end)
  have hsq : Δ ⊢[PRAAx] pmul p N' L₀ (pmul p N' L₀ B) ≐ fullWord p g (monus p (succ zero)) := by
    have hL₀B : Δ ⊢[PRAAx] pmul p N' L₀ B ≐ pmul p N' P_end Q_D :=
      (pmul_assoc p N' L₀ Q_P Q_D hp.wk).eqSymm.eqTrans
        (four_congr mulProg (.eqRefl _) (.eqRefl _) ((pmul_comm _ _ _ _ hp.wk).eqTrans hPe_fac) (.eqRefl _))
    exact (four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hL₀B).eqTrans
      ((pmul_comm _ _ _ _ hp.wk).eqTrans
        ((pmul_assoc p N' P_end Q_D L₀ hp.wk).eqTrans
          ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
            ((pmul_comm _ _ _ _ hp.wk).eqTrans wD.andE₂.andE₂)).eqTrans
            hinv_end.andE₂.andE₂.wk)))
  exact .botE _ (Algebra.FiniteFields.not_sq_dvd_cyc f₀ hK.wk hg1.wk hgp.wk he₀g hB hsq)

/-! ## Step 4: exact equality for `factorSum` and `rootDegree` -/

/-- Exact factor sum for `X^m − 1` over `F_p` restricted to degrees dividing `K`:
`factorSum(p, K, m, p ∸ 1) = gcd(m, p^K − 1)`. -/
theorem factor_sum_eq_gcd {p K m : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hK : Γ ⊢[PRAAx] le (succ zero) K) :
    Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p K m (monus p (succ zero))) ≐
      gcd m (monus (pw p K) (succ zero)) := by
  let g := gcd m (monus (pw p K) (succ zero))
  have hgpos : Γ ⊢[PRAAx] g ≐ succ (pred g) :=
    Foundations.ChineseRemainder.gcd_pos (Common.pos_of_one_le hm)
  have hg1 : Γ ⊢[PRAAx] le (succ zero) g := Common.one_le_of_pos hgpos
  have hgm : Γ ⊢[PRAAx] dvd g m := Prf.andE₁ (gcd_dvd_at hgpos)
  have hgp : Γ ⊢[PRAAx] dvd g (monus (pw p K) (succ zero)) := Prf.andE₂ (gcd_dvd_at hgpos)
  have hp := le_trans le_one_two hp2
  have hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) :=
    lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hg1)
  have hgN' : Γ ⊢[PRAAx] lt g (succ (WordField.width (g + g))) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_add_right g g) (WordField.Annihilator.room (g + g))) (le_succ_self _)
  have hinv := prod_out_inv (t := g) hp2 hw hgN'
  have hS := prodOut_fst (Γ := Γ) p (succ (WordField.width (g + g))) g (monus p (succ zero)) g
  have hrc : Γ ⊢[PRAAx] rOf (outAt p g (monus p (succ zero)) g) +
      cOf (outAt p g (monus p (succ zero)) g) ≐ g :=
    (congrAdd (congrFstT (congrFstT hS)).eqSymm (congrSndT hS).eqSymm).eqTrans hinv.andE₁.andE₁
  have hr0 := final_residual_zero hpc hp2 hK hg1 hgp
  have hgc : Γ ⊢[PRAAx] g ≐ cOf (outAt p g (monus p (succ zero)) g) :=
    hrc.eqSymm.eqTrans ((congrAdd hr0 (.eqRefl _)).eqTrans (zero_add _))
  have hlow : Γ ⊢[PRAAx] le g (app PacketPolynomial.factorSum (four p K m (monus p (succ zero)))) :=
    le_trans (le_congr hgc.eqSymm (.eqRefl _) (charge_le_factor_sum hpc hp2 hg1 hgp))
      (factor_sum_le_of_dvd hpc hg1 hgm hm)
  exact le_antisymm (factor_sum_gcd_le hpc hp2 hm) hlow

/-- Exact root degree of `X^m − 1` over `F_(p^K)` for every `K ≥ 1`:
`rootDegree(m, 0, 0, 1, p, K) = gcd(m, p^K − 1)`. -/
theorem root_degree_eq_gcd {p m K : PTm k}
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hK : Γ ⊢[PRAAx] le (succ zero) K) :
    Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six m zero zero (succ zero) p K) ≐
      gcd m (monus (pw p K) (succ zero)) := by
  have hz : Γ ⊢[PRAAx] zeroBit K ≐ zero :=
    (congrMul (leBit_of_lt hK) (.eqRefl _)).eqTrans (zero_mul _)
  refine ((readRootDegree m p K).eqTrans ((ite_of_succ (leBit_of_le hp2)).eqTrans
    ((ite_of_zero hz).eqTrans (four_congr PacketPolynomial.factorSum (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (residue_eq m p hm hp2))))).eqTrans ?_
  exact factor_sum_eq_gcd hpc hp2 hm hK

#print axioms factor_sum_eq_gcd
#print axioms root_degree_eq_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
