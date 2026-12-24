import IPRADerivations.Core.ScaledSumOrder
import IPRADerivations.Core.WeightedFubini
import IPRADerivations.Core.Search
import IPRADerivations.Core.Pairing
import IPRADerivations.Core.SumTactics
import IPRADerivations.AnalyticNumberTheory.Zeta.DyadicBandSum
import IPRADerivations.Probability.PerturbedMeshBandExpectation

/-!
# Dilation-Averaged Explicit-Formula Converse, Unramified Completion Monotonicity, & Higher Prime-Power Tail Majorants

General embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` imports) of the
finite discrete averaging, prime-power completion monotonicity, and higher prime-power (`ν ≥ 2`)
dyadic tail bounds from Sections 3.3 and 3.5 of the December 11, 2026 ERH preprint:

1. **Section 1 (`DilationAveraging`)**:
   - `dilation_avg_lower_of_pointwise` / `dilation_avg_upper_of_pointwise`: nonnegative kernel
     weights `η(u)` preserve pointwise bounds across the weighted average
     `M_lo · ∑_{u < U} η(u) ≤ ∑_{u < U} η(u) · S(u) ≤ M_hi · ∑_{u < U} η(u)`.
   - `dilation_avg_upper_witness` / `dilation_avg_lower_witness`: explicit primitive-recursive
     bounded-search extraction (`Search.mu`) finding `u_⋆ < U` with `1 ≤ η(u_⋆)` and
     `S(u_⋆) ≤ B` (resp. `B ≤ S(u_⋆)`) whenever `1 ≤ ∑_{u < U} η(u)` and the average obeys the
     corresponding bound.
   - `dilation_prime_fubini_exchange`: exact double-sum exchange between dilation averaging and
     prime-band summation via `WeightedFubini`.

2. **Section 2 (`UnramifiedCompletionMonotonicity`)**:
   - `unramified_weight_replacement_le`: cleared-denominator prime-weight replacement (`d_p ≤ 1/p`,
     i.e., `p · d_num(p) ≤ d_den(p)`) inside a nonnegatively weighted finite prime sum.
   - `prime_power_completion_lower_transfer`: adding nonnegative higher-power (`ν ≥ 2`) terms can
     only increase the unramified sum; bounding ramified primes by `E_ram` and higher powers by
     `E_higher_upper` yields both the completion monotonicity transfer (§3.5) and the reverse
     truncation bound (§3.3).

3. **Section 3 (`HigherPrimePowerTail`)**:
   - `prime_power_ge_two_base_le_isqrt`: `2 ≤ ν` and `p^ν ≤ B` imply `p · p ≤ B` and `p ≤ isqrt B`.
   - `prime_power_ge_two_exp_bound`: `2 ≤ p`, `p^ν ≤ B`, and `B < 2^{E + 1}` imply `ν ≤ E`.
   - `higher_prime_power_window_majorant`: summing any nonnegative weight bounded by `W_max` over
     pairs `(p, ν)` with `2 ≤ p ≤ isqrt B` and `2 ≤ ν ≤ E` is bounded by
     `isqrt B · (E ∸ 1) · W_max`.
   - `dyadic_higher_power_band_tail`: combining `DyadicBandSum.band_sum` with `2^J`-cleared dyadic
     geometric bands yields the uniform `2^J (2 a + 4 b)` tail majorant across all `J` bands.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DilationAveragedPrimeConverse

open_ipra exports
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicBandSum (Gs Rs band_sum)
open LeanProofs.IPRA.Probability.IndependentConcentration (inBandInd leInd_of_le leInd_of_gt)
open LeanProofs.IPRA.Probability.PerturbedMeshBandExpectation (inBandUnitBody inBandUnitBody_at sum_inBandInd_le_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Product body `f(i, fst z) · g(i, snd z)` over paired parameters `z = ⟨x₁, x₂⟩`. -/
def mulBody (f g : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, fstT (var 1)] f * Syn.subst ![var 0, sndT (var 1)] g

theorem inst2_mulBody (f g : PTm 2) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulBody f g) i (pairT x₁ x₂) ≐ inst2 f i x₁ * inst2 g i x₂ := by
  have hf : Syn.subst ![i, pairT x₁ x₂] (Syn.subst ![var 0, fstT (var 1)] f) =
      inst2 f i (fstT (pairT x₁ x₂)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hg : Syn.subst ![i, pairT x₁ x₂] (Syn.subst ![var 0, sndT (var 1)] g) =
      inst2 g i (sndT (pairT x₁ x₂)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (mulBody f g) i (pairT x₁ x₂) =
      inst2 f i (fstT (pairT x₁ x₂)) * inst2 g i (sndT (pairT x₁ x₂)) := by
    simp only [mulBody, inst2, PTm.subst_mul, hf, hg]
  rw [hrw]
  exact congrMul (congrInst2 f (.eqRefl i) (fst_pair x₁ x₂))
    (congrInst2 g (.eqRefl i) (snd_pair x₁ x₂))

/-! ## Section 1: Discrete Dilation-Averaging Extremal Bounds, Witness Extraction, & Fubini -/

/-- Weighted average lower bound: if `M_lo ≤ S(u)` for all `u < U`, then
`M_lo · ∑_{u < U} η(u) ≤ ∑_{u < U} η(u) · S(u)`. -/
theorem dilation_avg_lower_of_pointwise (η S : PTm 2) (U M_lo xη xS : PTm n)
    (hlo : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift U) ⟶
      le (Syn.shift M_lo) (inst2 S (var 0) (Syn.shift xS)))) :
    Γ ⊢[PRAAx] le (M_lo * ap2 (sumF η) U xη) (ap2 (sumF (mulBody η S)) U (pairT xη xS)) := by
  let P : Fm PTm (n + 1) :=
    le (Syn.shift M_lo * ap2 (sumF η) (var 0) (Syn.shift xη))
       (ap2 (sumF (mulBody η S)) (var 0) (pairT (Syn.shift xη) (Syn.shift xS)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst U) := by
    refine qfIndUpTo U (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      ipra_rw [sum_zero η xη, sum_zero (mulBody η S) (pairT xη xS)]
      ipra_le 0
    · simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let u := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt u (Syn.shift U) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hlu : Δ ⊢[PRAAx] le (Syn.shift M_lo) (inst2 S u (Syn.shift xS)) :=
        (hlo.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have eL := sum_succ' (Γ := Δ) η u (Syn.shift xη)
      have eR := sum_succ' (Γ := Δ) (mulBody η S) u (pairT (Syn.shift xη) (Syn.shift xS))
      have emul := inst2_mulBody (Γ := Δ) η S u (Syn.shift xη) (Syn.shift xS)
      have hpt := mul_le_mul_left (inst2 η u (Syn.shift xη)) hlu
      ipra_le sl ih + sl hpt with
        𝔞 (Syn.shift M_lo) * natEq eL - natEq eR - natEq emul
  simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

/-- Weighted average upper bound: if `S(u) ≤ M_hi` for all `u < U`, then
`∑_{u < U} η(u) · S(u) ≤ M_hi · ∑_{u < U} η(u)`. -/
theorem dilation_avg_upper_of_pointwise (η S : PTm 2) (U M_hi xη xS : PTm n)
    (hhi : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift U) ⟶
      le (inst2 S (var 0) (Syn.shift xS)) (Syn.shift M_hi))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (mulBody η S)) U (pairT xη xS)) (M_hi * ap2 (sumF η) U xη) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF (mulBody η S)) (var 0) (pairT (Syn.shift xη) (Syn.shift xS)))
       (Syn.shift M_hi * ap2 (sumF η) (var 0) (Syn.shift xη))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst U) := by
    refine qfIndUpTo U (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      ipra_rw [sum_zero η xη, sum_zero (mulBody η S) (pairT xη xS)]
      ipra_le 0
    · simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let u := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt u (Syn.shift U) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hhu : Δ ⊢[PRAAx] le (inst2 S u (Syn.shift xS)) (Syn.shift M_hi) :=
        (hhi.allOpen.wk.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
      have eL := sum_succ' (Γ := Δ) (mulBody η S) u (pairT (Syn.shift xη) (Syn.shift xS))
      have eR := sum_succ' (Γ := Δ) η u (Syn.shift xη)
      have emul := inst2_mulBody (Γ := Δ) η S u (Syn.shift xη) (Syn.shift xS)
      have hpt := mul_le_mul_left (inst2 η u (Syn.shift xη)) hhu
      ipra_le sl ih + sl hpt with
        natEq eL + natEq emul - 𝔞 (Syn.shift M_hi) * natEq eR
  simp only [P, subst_le, PTm.subst_mul, subst_ap2, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at main
  exact main

/-- Test body `1 ∸ sg(η(u) · [S(u) ≤ B])` over `0 = u`, `1 = ⟨B, ⟨xη, xS⟩⟩`:
equals `0` iff `1 ≤ η(u)` and `S(u) ≤ B`. -/
def upperWitnessTest (η S : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  let xx := sndT (var 1)
  let ηu := Syn.subst ![var 0, fstT xx] η
  let Su := Syn.subst ![var 0, sndT xx] S
  monus one (sg (ηu * monus one (sg (monus Su B))))

theorem upperWitnessTest_at (η S : PTm 2) (u B xη xS : PTm n) :
    Γ ⊢[PRAAx] inst2 (upperWitnessTest η S) u (pairT B (pairT xη xS)) ≐
      monus one (sg (inst2 η u xη * monus one (sg (monus (inst2 S u xS) B)))) := by
  let p := pairT B (pairT xη xS)
  have hη : Syn.subst ![u, p] (Syn.subst ![var 0, fstT (sndT (var 1))] η) =
      inst2 η u (fstT (sndT p)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hS : Syn.subst ![u, p] (Syn.subst ![var 0, sndT (sndT (var 1))] S) =
      inst2 S u (sndT (sndT p)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (upperWitnessTest η S) u p =
      monus one (sg (inst2 η u (fstT (sndT p)) *
        monus one (sg (monus (inst2 S u (sndT (sndT p))) (fstT p))))) := by
    simp [upperWitnessTest, inst2, sg, one, hη, hS]
  rw [hrw]
  have eB : Γ ⊢[PRAAx] fstT p ≐ B := fst_pair _ _
  have exη : Γ ⊢[PRAAx] fstT (sndT p) ≐ xη := (snd_pair _ _).fstE
  have exS : Γ ⊢[PRAAx] sndT (sndT p) ≐ xS := (snd_pair _ _).sndE
  exact congrMonus (.eqRefl one) (Common.congrSg (congrMul
    (congrInst2 η (.eqRefl u) exη)
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus (congrInst2 S (.eqRefl u) exS) eB)))))

/-- Test body `1 ∸ sg(η(u) · [B ≤ S(u)])` over `0 = u`, `1 = ⟨B, ⟨xη, xS⟩⟩`:
equals `0` iff `1 ≤ η(u)` and `B ≤ S(u)`. -/
def lowerWitnessTest (η S : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  let xx := sndT (var 1)
  let ηu := Syn.subst ![var 0, fstT xx] η
  let Su := Syn.subst ![var 0, sndT xx] S
  monus one (sg (ηu * monus one (sg (monus B Su))))

theorem lowerWitnessTest_at (η S : PTm 2) (u B xη xS : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowerWitnessTest η S) u (pairT B (pairT xη xS)) ≐
      monus one (sg (inst2 η u xη * monus one (sg (monus B (inst2 S u xS))))) := by
  let p := pairT B (pairT xη xS)
  have hη : Syn.subst ![u, p] (Syn.subst ![var 0, fstT (sndT (var 1))] η) =
      inst2 η u (fstT (sndT p)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hS : Syn.subst ![u, p] (Syn.subst ![var 0, sndT (sndT (var 1))] S) =
      inst2 S u (sndT (sndT p)) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst2 (lowerWitnessTest η S) u p =
      monus one (sg (inst2 η u (fstT (sndT p)) *
        monus one (sg (monus (fstT p) (inst2 S u (sndT (sndT p))))))) := by
    simp [lowerWitnessTest, inst2, sg, one, hη, hS]
  rw [hrw]
  have eB : Γ ⊢[PRAAx] fstT p ≐ B := fst_pair _ _
  have exη : Γ ⊢[PRAAx] fstT (sndT p) ≐ xη := (snd_pair _ _).fstE
  have exS : Γ ⊢[PRAAx] sndT (sndT p) ≐ xS := (snd_pair _ _).sndE
  exact congrMonus (.eqRefl one) (Common.congrSg (congrMul
    (congrInst2 η (.eqRefl u) exη)
    (congrMonus (.eqRefl one) (Common.congrSg (congrMonus eB (congrInst2 S (.eqRefl u) exS))))))

/-- Strict weighted average lower bound: if `1 ≤ ∑_{u < U} η(u)` and `B < S(u)` for every `u < U`
with `1 ≤ η(u)`, then `B · ∑_{u < U} η(u) < ∑_{u < U} η(u) · S(u)`. -/
private theorem strict_avg_lower (η S : PTm 2) (U B xη xS : PTm n)
    (hpos : Γ ⊢[PRAAx] le one (ap2 (sumF η) U xη))
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift U) ⟶
      le one (inst2 η (var 0) (Syn.shift xη)) ⟶
      lt (Syn.shift B) (inst2 S (var 0) (Syn.shift xS)))) :
    Γ ⊢[PRAAx] lt (B * ap2 (sumF η) U xη) (ap2 (sumF (mulBody η S)) U (pairT xη xS)) := by
  let P : Fm PTm (n + 1) :=
    le (Syn.shift B * ap2 (sumF η) (var 0) (Syn.shift xη) +
        sg (ap2 (sumF η) (var 0) (Syn.shift xη)))
       (ap2 (sumF (mulBody η S)) (var 0) (pairT (Syn.shift xη) (Syn.shift xS)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst U) := by
    refine qfIndUpTo U (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, sg, PTm.subst_monus,
        one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      ipra_rw [sum_zero η xη, sum_zero (mulBody η S) (pairT xη xS)]
      have hsg0 : Γ ⊢[PRAAx] sg (zero : PTm n) ≐ zero := sg_zero
      unfold sg at hsg0
      ipra_le 0 with -natEq hsg0
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        sg, PTm.subst_monus, one, ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let u := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt u (Syn.shift U) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have eL := sum_succ' (Γ := Δ) η u (Syn.shift xη)
      have eR := sum_succ' (Γ := Δ) (mulBody η S) u (pairT (Syn.shift xη) (Syn.shift xS))
      have emul := inst2_mulBody (Γ := Δ) η S u (Syn.shift xη) (Syn.shift xS)
      let W := ap2 (sumF η) u (Syn.shift xη)
      let ηu := inst2 η u (Syn.shift xη)
      let Su := inst2 S u (Syn.shift xS)
      refine .orE (zero_or_succ ηu) ?_ ?_
      · let Δ0 : List (Fm PTm (n + 1)) := (ηu ≐ zero) :: Δ
        change Δ0 ⊢[PRAAx] _
        have hη0 : Δ0 ⊢[PRAAx] ηu ≐ zero := Prf.hyp0
        have esg_eq : Δ0 ⊢[PRAAx] sg (ap2 (sumF η) (succ u) (Syn.shift xη)) ≐ sg W :=
          Common.congrSg (eL.wk.eqTrans ((congrAdd (.eqRefl W) hη0).eqTrans (add_zero W)))
        unfold sg at esg_eq
        ipra_le sl ih.wk with
          𝔞 (Syn.shift B) * natEq eL.wk + natEq esg_eq - natEq eR.wk - natEq emul.wk +
          (𝔞 (Syn.shift B) - 𝔞 Su) * natEq hη0
      · let Δ1 : List (Fm PTm (n + 1)) := (ηu ≐ succ (pred ηu)) :: Δ
        change Δ1 ⊢[PRAAx] _
        have hη1 : Δ1 ⊢[PRAAx] le one ηu :=
          le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred ηu)))
        have hlt_S : Δ1 ⊢[PRAAx] lt (Syn.shift B) Su :=
          ((hall.allOpen.wk.wk.wk : Δ1 ⊢[PRAAx] _).impE Prf.hyp0.wk).impE hη1
        have hsg_le : Δ1 ⊢[PRAAx] le (sg (ap2 (sumF η) (succ u) (Syn.shift xη))) (sg W + one) := by
          have h1 : Δ1 ⊢[PRAAx] le (sg (ap2 (sumF η) (succ u) (Syn.shift xη))) one :=
            Common.sg_le_one _
          ipra_le sl h1 + 𝔞 (sg W)
        have hpt : Δ1 ⊢[PRAAx] le (ηu * succ (Syn.shift B)) (ηu * Su) :=
          mul_le_mul_left ηu hlt_S
        have hη_le : Δ1 ⊢[PRAAx] le (Syn.shift B * ηu + one) (ηu * Su) := by
          ipra_le sl hpt + sl hη1
        unfold sg at hsg_le
        ipra_le sl ih.wk + sl hsg_le + sl hη_le with
          𝔞 (Syn.shift B) * natEq eL.wk - natEq eR.wk - natEq emul.wk
  simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, sg, PTm.subst_monus,
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at main
  have hsg1 : Γ ⊢[PRAAx] sg (ap2 (sumF η) U xη) ≐ one :=
    (Common.congrSg (Common.pos_of_one_le hpos)).eqTrans (sg_succ _)
  unfold sg at hsg1
  ipra_le sl main with -natEq hsg1

/-- **Discrete Dilation-Averaging Upper-Bound Witness Extraction**:
if `1 ≤ ∑_{u < U} η(u)` and `∑_{u < U} η(u) · S(u) ≤ B · ∑_{u < U} η(u)`, then the explicit
bounded-search witness `u_⋆ = Search.mu (upperWitnessTest η S) U ⟨B, ⟨xη, xS⟩⟩` satisfies
`u_⋆ < U`, `1 ≤ η(u_⋆)`, and `S(u_⋆) ≤ B`. -/
theorem dilation_avg_upper_witness (η S : PTm 2) (U B xη xS : PTm n)
    (hpos : Γ ⊢[PRAAx] le one (ap2 (sumF η) U xη))
    (havg : Γ ⊢[PRAAx] le (ap2 (sumF (mulBody η S)) U (pairT xη xS)) (B * ap2 (sumF η) U xη)) :
    let u_s := Search.mu (upperWitnessTest η S) U (pairT B (pairT xη xS))
    Γ ⊢[PRAAx] lt u_s U ⋏ le one (inst2 η u_s xη) ⋏ le (inst2 S u_s xS) B := by
  intro u_s
  let par := pairT B (pairT xη xS)
  have hspec := Search.search_spec (Γ := Γ) (f := upperWitnessTest η S) U zero par
  have hmu_le : Γ ⊢[PRAAx] le u_s U := hspec.andE₁
  have hmu_lt : Γ ⊢[PRAAx] lt u_s U := by
    ipra_cases (lt_or_le u_s U) as [hlt, hge] with [hpos, havg, hspec, hmu_le]
    · exact hlt
    · have hmu_eq : (le U u_s :: Γ) ⊢[PRAAx] u_s ≐ U := le_antisymm hmu_le hge
      have hstrict := strict_avg_lower (Γ := le U u_s :: Γ) η S U B xη xS hpos (.allI (.impI (.impI ?_)))
      · exact .botE _ (le_lt_absurd _ havg hstrict)
      · let u := (var 0 : PTm (n + 1))
        let Δ : List (Fm PTm (n + 1)) :=
          le one (inst2 η u (Syn.shift xη)) :: lt u (Syn.shift U) :: (le U u_s :: Γ).map Fm.shift
        change Δ ⊢[PRAAx] _
        have hlt_mu : Δ ⊢[PRAAx] lt u (Syn.shift u_s) := by
          have hs := hmu_eq.shift; simp only [Fm.shift, Fm.subst_eq] at hs
          exact lt_congr (.eqRefl u) (hs.wk.wk.eqSymm) Prf.hyp1
        have hmu_s : Syn.shift u_s = Search.mu (upperWitnessTest η S) (Syn.shift U) (Syn.shift par) := by
          simp [u_s, par, Search.mu, Syn.shift]
        rw [hmu_s] at hlt_mu
        have hne0 := Search.search_minimal (f := upperWitnessTest η S) hlt_mu
        have hpar_s : Syn.shift par = pairT (Syn.shift B) (pairT (Syn.shift xη) (Syn.shift xS)) := by
          simp [par, Syn.shift]
        have eat : Δ ⊢[PRAAx] inst2 (upperWitnessTest η S) u (Syn.shift par) ≐
            monus one (sg (inst2 η u (Syn.shift xη) * monus one (sg (monus (inst2 S u (Syn.shift xS)) (Syn.shift B))))) := by
          rw [hpar_s]; exact upperWitnessTest_at η S u _ _ _
        ipra_cases (lt_or_le (Syn.shift B) (inst2 S u (Syn.shift xS))) as [hok, hle]
          with [hne0, eat]
        · exact hok
        · let Δ_hle : List (Fm PTm (n + 1)) := le (inst2 S u (Syn.shift xS)) (Syn.shift B) :: Δ
          have hsg_m : Δ_hle ⊢[PRAAx] monus one (sg (monus (inst2 S u (Syn.shift xS)) (Syn.shift B))) ≐ one :=
            (congrMonus (.eqRefl one) ((Common.congrSg hle).eqTrans sg_zero)).eqTrans (monus_zero one)
          have hpos_η : Δ_hle ⊢[PRAAx] le one (inst2 η u (Syn.shift xη)) := Prf.hyp0.wk
          have hsg_p : Δ_hle ⊢[PRAAx]
              sg (inst2 η u (Syn.shift xη) * monus one (sg (monus (inst2 S u (Syn.shift xS)) (Syn.shift B)))) ≐ one :=
            (Common.congrSg (Common.pos_of_one_le
              (le_congr (.eqRefl one) ((congrMul (.eqRefl _) hsg_m).eqTrans (Common.mul_one_right _)).eqSymm hpos_η))).eqTrans
              (sg_succ _)
          have h0 : Δ_hle ⊢[PRAAx] inst2 (upperWitnessTest η S) u (Syn.shift par) ≐ zero :=
            eat.eqTrans ((congrMonus (.eqRefl one) hsg_p).eqTrans (monus_self one))
          exact .botE _ (hne0.impE h0)
  have hf0 : Γ ⊢[PRAAx] inst2 (upperWitnessTest η S) u_s par ≐ zero :=
    hspec.andE₂.andE₁.impE hmu_lt
  have eat := upperWitnessTest_at (Γ := Γ) η S u_s B xη xS
  have hprod_pos : Γ ⊢[PRAAx]
      le one (inst2 η u_s xη * monus one (sg (monus (inst2 S u_s xS) B))) := by
    have h0 := eat.eqSymm.eqTrans hf0
    ipra_cases (zero_or_succ (inst2 η u_s xη * monus one (sg (monus (inst2 S u_s xS) B))))
      as [hz, hs] with [h0]
    · have h1 := h0.eqSymm.eqTrans ((congrMonus (.eqRefl one) ((Common.congrSg hz).eqTrans sg_zero)).eqTrans (monus_zero one))
      exact .botE _ (succ_ne_zero (a := zero) h1.eqSymm)
    · exact le_congr (.eqRefl one) hs.eqSymm (Order.succ_le_succ (zero_le _))
  have hη1 : Γ ⊢[PRAAx] le one (inst2 η u_s xη) := by
    ipra_cases (zero_or_succ (inst2 η u_s xη)) as [hz, hs] with [hprod_pos]
    · have h1 := le_congr (.eqRefl one) ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _)) hprod_pos
      exact .botE _ (le_lt_absurd _ h1 (le_refl one))
    · exact le_congr (.eqRefl one) hs.eqSymm (Order.succ_le_succ (zero_le _))
  have hS_le : Γ ⊢[PRAAx] le (inst2 S u_s xS) B := by
    ipra_cases (lt_or_le B (inst2 S u_s xS)) as [hlt, hle] with [hprod_pos]
    · let Δ_lt : List (Fm PTm n) := lt B (inst2 S u_s xS) :: Γ
      have h1m : Δ_lt ⊢[PRAAx] le one (monus (inst2 S u_s xS) B) := by
        have hm := Common.le_add_monus (Γ := Δ_lt) (inst2 S u_s xS) B
        ipra_le sl hlt + sl hm
      have hsg1 : Δ_lt ⊢[PRAAx] sg (monus (inst2 S u_s xS) B) ≐ one :=
        (Common.congrSg (Common.pos_of_one_le h1m)).eqTrans (sg_succ _)
      have h_m0 : Δ_lt ⊢[PRAAx] monus one (sg (monus (inst2 S u_s xS) B)) ≐ zero :=
        (congrMonus (.eqRefl one) hsg1).eqTrans (monus_self one)
      have h1 := le_congr (.eqRefl one) ((congrMul (.eqRefl _) h_m0).eqTrans (mul_zero _)) hprod_pos
      exact .botE _ (le_lt_absurd _ h1 (le_refl one))
    · exact hle
  exact .andI hmu_lt (.andI hη1 hS_le)

/-- Strict weighted average upper bound: if `1 ≤ ∑_{u < U} η(u)` and `S(u) < B` for every `u < U`
with `1 ≤ η(u)`, then `∑_{u < U} η(u) · S(u) < B · ∑_{u < U} η(u)`. -/
private theorem strict_avg_upper (η S : PTm 2) (U B xη xS : PTm n)
    (hpos : Γ ⊢[PRAAx] le one (ap2 (sumF η) U xη))
    (hall : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift U) ⟶
      le one (inst2 η (var 0) (Syn.shift xη)) ⟶
      lt (inst2 S (var 0) (Syn.shift xS)) (Syn.shift B))) :
    Γ ⊢[PRAAx] lt (ap2 (sumF (mulBody η S)) U (pairT xη xS)) (B * ap2 (sumF η) U xη) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF (mulBody η S)) (var 0) (pairT (Syn.shift xη) (Syn.shift xS)) +
        sg (ap2 (sumF η) (var 0) (Syn.shift xη)))
       (Syn.shift B * ap2 (sumF η) (var 0) (Syn.shift xη))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst U) := by
    refine qfIndUpTo U (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, sg, PTm.subst_monus,
        one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      ipra_rw [sum_zero η xη, sum_zero (mulBody η S) (pairT xη xS)]
      have hsg0 : Γ ⊢[PRAAx] sg (zero : PTm n) ≐ zero := sg_zero
      unfold sg at hsg0
      ipra_le 0 with natEq hsg0
    · simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_pairT,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        sg, PTm.subst_monus, one, ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let u := (var 0 : PTm (n + 1))
      let Δ : List (Fm PTm (n + 1)) := lt u (Syn.shift U) :: P :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] _
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have eL := sum_succ' (Γ := Δ) (mulBody η S) u (pairT (Syn.shift xη) (Syn.shift xS))
      have eR := sum_succ' (Γ := Δ) η u (Syn.shift xη)
      have emul := inst2_mulBody (Γ := Δ) η S u (Syn.shift xη) (Syn.shift xS)
      let W := ap2 (sumF η) u (Syn.shift xη)
      let ηu := inst2 η u (Syn.shift xη)
      let Su := inst2 S u (Syn.shift xS)
      refine .orE (zero_or_succ ηu) ?_ ?_
      · let Δ0 : List (Fm PTm (n + 1)) := (ηu ≐ zero) :: Δ
        change Δ0 ⊢[PRAAx] _
        have hη0 : Δ0 ⊢[PRAAx] ηu ≐ zero := Prf.hyp0
        have esg_eq : Δ0 ⊢[PRAAx] sg (ap2 (sumF η) (succ u) (Syn.shift xη)) ≐ sg W :=
          Common.congrSg (eR.wk.eqTrans ((congrAdd (.eqRefl W) hη0).eqTrans (add_zero W)))
        unfold sg at esg_eq
        ipra_le sl ih.wk with
          natEq eL.wk + natEq emul.wk + natEq esg_eq - 𝔞 (Syn.shift B) * natEq eR.wk +
          (𝔞 Su - 𝔞 (Syn.shift B)) * natEq hη0
      · let Δ1 : List (Fm PTm (n + 1)) := (ηu ≐ succ (pred ηu)) :: Δ
        change Δ1 ⊢[PRAAx] _
        have hη1 : Δ1 ⊢[PRAAx] le one ηu :=
          le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred ηu)))
        have hlt_S : Δ1 ⊢[PRAAx] lt Su (Syn.shift B) :=
          ((hall.allOpen.wk.wk.wk : Δ1 ⊢[PRAAx] _).impE Prf.hyp0.wk).impE hη1
        have hsg_le : Δ1 ⊢[PRAAx] le (sg (ap2 (sumF η) (succ u) (Syn.shift xη))) (sg W + one) := by
          have h1 : Δ1 ⊢[PRAAx] le (sg (ap2 (sumF η) (succ u) (Syn.shift xη))) one :=
            Common.sg_le_one _
          ipra_le sl h1 + 𝔞 (sg W)
        have hpt : Δ1 ⊢[PRAAx] le (ηu * succ Su) (ηu * Syn.shift B) :=
          mul_le_mul_left ηu hlt_S
        have hη_le : Δ1 ⊢[PRAAx] le (ηu * Su + one) (Syn.shift B * ηu) := by
          ipra_le sl hpt + sl hη1
        unfold sg at hsg_le
        ipra_le sl ih.wk + sl hsg_le + sl hη_le with
          natEq eL.wk + natEq emul.wk - 𝔞 (Syn.shift B) * natEq eR.wk
  simp only [P, subst_le, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, sg, PTm.subst_monus,
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at main
  have hsg1 : Γ ⊢[PRAAx] sg (ap2 (sumF η) U xη) ≐ one :=
    (Common.congrSg (Common.pos_of_one_le hpos)).eqTrans (sg_succ _)
  unfold sg at hsg1
  ipra_le sl main with natEq hsg1

/-- **Discrete Dilation-Averaging Lower-Bound Witness Extraction**:
if `1 ≤ ∑_{u < U} η(u)` and `B · ∑_{u < U} η(u) ≤ ∑_{u < U} η(u) · S(u)`, then the explicit
bounded-search witness `u_⋆ = Search.mu (lowerWitnessTest η S) U ⟨B, ⟨xη, xS⟩⟩` satisfies
`u_⋆ < U`, `1 ≤ η(u_⋆)`, and `B ≤ S(u_⋆)`. -/
theorem dilation_avg_lower_witness (η S : PTm 2) (U B xη xS : PTm n)
    (hpos : Γ ⊢[PRAAx] le one (ap2 (sumF η) U xη))
    (havg : Γ ⊢[PRAAx] le (B * ap2 (sumF η) U xη) (ap2 (sumF (mulBody η S)) U (pairT xη xS))) :
    let u_s := Search.mu (lowerWitnessTest η S) U (pairT B (pairT xη xS))
    Γ ⊢[PRAAx] lt u_s U ⋏ le one (inst2 η u_s xη) ⋏ le B (inst2 S u_s xS) := by
  intro u_s
  let par := pairT B (pairT xη xS)
  have hspec := Search.search_spec (Γ := Γ) (f := lowerWitnessTest η S) U zero par
  have hmu_le : Γ ⊢[PRAAx] le u_s U := hspec.andE₁
  have hmu_lt : Γ ⊢[PRAAx] lt u_s U := by
    ipra_cases (lt_or_le u_s U) as [hlt, hge] with [hpos, havg, hspec, hmu_le]
    · exact hlt
    · have hmu_eq : (le U u_s :: Γ) ⊢[PRAAx] u_s ≐ U := le_antisymm hmu_le hge
      have hstrict := strict_avg_upper (Γ := le U u_s :: Γ) η S U B xη xS hpos (.allI (.impI (.impI ?_)))
      · exact .botE _ (le_lt_absurd _ havg hstrict)
      · let u := (var 0 : PTm (n + 1))
        let Δ : List (Fm PTm (n + 1)) :=
          le one (inst2 η u (Syn.shift xη)) :: lt u (Syn.shift U) :: (le U u_s :: Γ).map Fm.shift
        change Δ ⊢[PRAAx] _
        have hlt_mu : Δ ⊢[PRAAx] lt u (Syn.shift u_s) := by
          have hs := hmu_eq.shift; simp only [Fm.shift, Fm.subst_eq] at hs
          exact lt_congr (.eqRefl u) (hs.wk.wk.eqSymm) Prf.hyp1
        have hmu_s : Syn.shift u_s = Search.mu (lowerWitnessTest η S) (Syn.shift U) (Syn.shift par) := by
          simp [u_s, par, Search.mu, Syn.shift]
        rw [hmu_s] at hlt_mu
        have hne0 := Search.search_minimal (f := lowerWitnessTest η S) hlt_mu
        have hpar_s : Syn.shift par = pairT (Syn.shift B) (pairT (Syn.shift xη) (Syn.shift xS)) := by
          simp [par, Syn.shift]
        have eat : Δ ⊢[PRAAx] inst2 (lowerWitnessTest η S) u (Syn.shift par) ≐
            monus one (sg (inst2 η u (Syn.shift xη) * monus one (sg (monus (Syn.shift B) (inst2 S u (Syn.shift xS)))))) := by
          rw [hpar_s]; exact lowerWitnessTest_at η S u _ _ _
        ipra_cases (lt_or_le (inst2 S u (Syn.shift xS)) (Syn.shift B)) as [hok, hle]
          with [hne0, eat]
        · exact hok
        · let Δ_hle : List (Fm PTm (n + 1)) := le (Syn.shift B) (inst2 S u (Syn.shift xS)) :: Δ
          have hsg_m : Δ_hle ⊢[PRAAx] monus one (sg (monus (Syn.shift B) (inst2 S u (Syn.shift xS)))) ≐ one :=
            (congrMonus (.eqRefl one) ((Common.congrSg hle).eqTrans sg_zero)).eqTrans (monus_zero one)
          have hpos_η : Δ_hle ⊢[PRAAx] le one (inst2 η u (Syn.shift xη)) := Prf.hyp0.wk
          have hsg_p : Δ_hle ⊢[PRAAx]
              sg (inst2 η u (Syn.shift xη) * monus one (sg (monus (Syn.shift B) (inst2 S u (Syn.shift xS))))) ≐ one :=
            (Common.congrSg (Common.pos_of_one_le
              (le_congr (.eqRefl one) ((congrMul (.eqRefl _) hsg_m).eqTrans (Common.mul_one_right _)).eqSymm hpos_η))).eqTrans
              (sg_succ _)
          have h0 : Δ_hle ⊢[PRAAx] inst2 (lowerWitnessTest η S) u (Syn.shift par) ≐ zero :=
            eat.eqTrans ((congrMonus (.eqRefl one) hsg_p).eqTrans (monus_self one))
          exact .botE _ (hne0.impE h0)
  have hf0 : Γ ⊢[PRAAx] inst2 (lowerWitnessTest η S) u_s par ≐ zero :=
    hspec.andE₂.andE₁.impE hmu_lt
  have eat := lowerWitnessTest_at (Γ := Γ) η S u_s B xη xS
  have hprod_pos : Γ ⊢[PRAAx]
      le one (inst2 η u_s xη * monus one (sg (monus B (inst2 S u_s xS)))) := by
    have h0 := eat.eqSymm.eqTrans hf0
    ipra_cases (zero_or_succ (inst2 η u_s xη * monus one (sg (monus B (inst2 S u_s xS)))))
      as [hz, hs] with [h0]
    · have h1 := h0.eqSymm.eqTrans ((congrMonus (.eqRefl one) ((Common.congrSg hz).eqTrans sg_zero)).eqTrans (monus_zero one))
      exact .botE _ (succ_ne_zero (a := zero) h1.eqSymm)
    · exact le_congr (.eqRefl one) hs.eqSymm (Order.succ_le_succ (zero_le _))
  have hη1 : Γ ⊢[PRAAx] le one (inst2 η u_s xη) := by
    ipra_cases (zero_or_succ (inst2 η u_s xη)) as [hz, hs] with [hprod_pos]
    · have h1 := le_congr (.eqRefl one) ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _)) hprod_pos
      exact .botE _ (le_lt_absurd _ h1 (le_refl one))
    · exact le_congr (.eqRefl one) hs.eqSymm (Order.succ_le_succ (zero_le _))
  have hS_ge : Γ ⊢[PRAAx] le B (inst2 S u_s xS) := by
    ipra_cases (lt_or_le (inst2 S u_s xS) B) as [hlt, hle] with [hprod_pos]
    · let Δ_lt : List (Fm PTm n) := lt (inst2 S u_s xS) B :: Γ
      have h1m : Δ_lt ⊢[PRAAx] le one (monus B (inst2 S u_s xS)) := by
        have hm := Common.le_add_monus (Γ := Δ_lt) B (inst2 S u_s xS)
        ipra_le sl hlt + sl hm
      have hsg1 : Δ_lt ⊢[PRAAx] sg (monus B (inst2 S u_s xS)) ≐ one :=
        (Common.congrSg (Common.pos_of_one_le h1m)).eqTrans (sg_succ _)
      have h_m0 : Δ_lt ⊢[PRAAx] monus one (sg (monus B (inst2 S u_s xS))) ≐ zero :=
        (congrMonus (.eqRefl one) hsg1).eqTrans (monus_self one)
      have h1 := le_congr (.eqRefl one) ((congrMul (.eqRefl _) h_m0).eqTrans (mul_zero _)) hprod_pos
      exact .botE _ (le_lt_absurd _ h1 (le_refl one))
    · exact hle
  exact .andI hmu_lt (.andI hη1 hS_ge)

/-- **Exact Fubini Exchange for Dilation-Averaged Prime Sums**:
`∑_{u < U} η(u) · (∑_{p < P} w(p) · K(u, p)) ≐ ∑_{p < P} w(p) · (∑_{u < U} η(u) · K(u, p))`. -/
def dilationPrimeMatrix (η w : PTm 2) (K : PTm 3) : PTm 3 :=
  Syn.subst ![var 0, fstT (var 2)] η *
    Syn.subst ![var 1, sndT (var 2)] w *
    K

theorem dilationPrimeMatrix_at (η w : PTm 2) (K : PTm 3) (u p xη xw : PTm n) :
    Γ ⊢[PRAAx] inst3 (dilationPrimeMatrix η w K) u p (pairT xη xw) ≐
      inst2 η u xη * inst2 w p xw * inst3 K u p (pairT xη xw) := by
  let px := pairT xη xw
  have hη : Syn.subst ![u, p, px] (Syn.subst ![var 0, fstT (var 2)] η) = inst2 η u (fstT px) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hw : Syn.subst ![u, p, px] (Syn.subst ![var 1, sndT (var 2)] w) = inst2 w p (sndT px) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp
  have hrw : inst3 (dilationPrimeMatrix η w K) u p px =
      inst2 η u (fstT px) * inst2 w p (sndT px) * inst3 K u p px := by
    simp only [dilationPrimeMatrix, inst3, PTm.subst_mul, hη, hw]
  rw [hrw]
  exact congrMul (congrMul (congrInst2 η (.eqRefl u) (fst_pair xη xw))
    (congrInst2 w (.eqRefl p) (snd_pair xη xw))) (.eqRefl _)

theorem dilation_prime_fubini_exchange (η w : PTm 2) (K : PTm 3) (U P xη xw : PTm n) :
    let M := dilationPrimeMatrix η w K
    let px := pairT xη xw
    Γ ⊢[PRAAx] ap2 (sumF (oB M)) U (pairT P px) ≐ ap2 (sumF (pB M)) P (pairT U px) :=
  fubini (dilationPrimeMatrix η w K) U P (pairT xη xw)

/-! ## Section 2: Unramified `d_p ≤ 1/p` Cleared Comparison & Completion Monotonicity -/

/-- **Unramified Prime-Weight Replacement (`d_p ≤ 1/p`, cleared)**:
if `p · d_num(p) ≤ d_den(p)` for every `p < P`, then for any nonnegative weights `F(p)` and
`H(p)`, replacing `d_num(p) / d_den(p)` by `1 / p` (cleared by multiplying both sides by
`p · d_den(p)` through `Q(p) = d_den(p) / d_den(p)` / `p · Q_p(p)`) only increases the sum:
`∑_{p < P} d_num(p) · p · Q_p(p) · F(p) · H(p) ≤ ∑_{p < P} d_den(p) · Q_p(p) · F(p) · H(p)`. -/
theorem unramified_weight_replacement_le (dnum dden pQ FH : PTm 2) (P xd xQ xF : PTm n)
    (hdp : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      le (var 0 * inst2 dnum (var 0) (Syn.shift xd)) (inst2 dden (var 0) (Syn.shift xd)))) :
    let lhs := mulBody (mulBody (mulBody (var 0) dnum) pQ) FH
    let rhs := mulBody (mulBody dden pQ) FH
    Γ ⊢[PRAAx] le
      (ap2 (sumF lhs) P (pairT (pairT (pairT xd xd) xQ) xF))
      (ap2 (sumF rhs) P (pairT (pairT xd xQ) xF)) := by
  intro lhs rhs
  refine sum_le_params lhs rhs _ _ P (.allI (.impI ?_))
  let p := (var 0 : PTm (n + 1))
  let Δ : List (Fm PTm (n + 1)) := lt p (Syn.shift P) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] _
  have h1 : Δ ⊢[PRAAx] le (p * inst2 dnum p (Syn.shift xd)) (inst2 dden p (Syn.shift xd)) :=
    (hdp.allOpen.wk : Δ ⊢[PRAAx] _).impE Prf.hyp0
  have hscale := mul_le_mul_right (inst2 pQ p (Syn.shift xQ) * inst2 FH p (Syn.shift xF)) h1
  have eL1 := inst2_mulBody (Γ := Δ) (mulBody (mulBody (var 0) dnum) pQ) FH p (pairT (pairT (Syn.shift xd) (Syn.shift xd)) (Syn.shift xQ)) (Syn.shift xF)
  have eL2 := inst2_mulBody (Γ := Δ) (mulBody (var 0) dnum) pQ p (pairT (Syn.shift xd) (Syn.shift xd)) (Syn.shift xQ)
  have eL3 := inst2_mulBody (Γ := Δ) (var 0) dnum p (Syn.shift xd) (Syn.shift xd)
  have eR1 := inst2_mulBody (Γ := Δ) (mulBody dden pQ) FH p (pairT (Syn.shift xd) (Syn.shift xQ)) (Syn.shift xF)
  have eR2 := inst2_mulBody (Γ := Δ) dden pQ p (Syn.shift xd) (Syn.shift xQ)
  have eL : Δ ⊢[PRAAx] inst2 lhs p (Syn.shift (pairT (pairT (pairT xd xd) xQ) xF)) ≐
      p * inst2 dnum p (Syn.shift xd) * inst2 pQ p (Syn.shift xQ) * inst2 FH p (Syn.shift xF) := by
    simp only [shift_pairT, lhs]
    exact eL1.eqTrans (congrMul (eL2.eqTrans (congrMul (eL3.eqTrans (congrMul (by simp only [inst2, Syn.subst_var, Matrix.cons_val_zero]; exact .eqRefl p) (.eqRefl _))) (.eqRefl _))) (.eqRefl _))
  have eR : Δ ⊢[PRAAx] inst2 rhs p (Syn.shift (pairT (pairT xd xQ) xF)) ≐
      inst2 dden p (Syn.shift xd) * inst2 pQ p (Syn.shift xQ) * inst2 FH p (Syn.shift xF) := by
    simp only [shift_pairT, rhs]
    exact eR1.eqTrans (congrMul eR2 (.eqRefl _))
  ipra_le sl hscale with natEq eR - natEq eL

/-- **Prime-Power Completion Monotonicity & Truncation Transfer**:
combining `S_first ≤ S_unram_all` (from `d_p ≤ 1/p` and nonnegative `ν ≥ 2` completion, §3.5),
`S_full ≤ S_unram_all + E_ram` (ramified prime-power bound), `Target + E_ram ≤ S_full` (explicit
formula lower bound), and optionally `S_unram_all ≤ S_first + E_higher_upper` (reverse `ν ≥ 2`
tail truncation, §3.3):
1. `Target ≤ S_unram_all`, and
2. `Target ≤ S_first + E_higher_upper`. -/
theorem prime_power_completion_lower_transfer
    (S_first S_unram_all S_full Target E_ram E_higher_upper : PTm n)
    (hram : Γ ⊢[PRAAx] le S_full (S_unram_all + E_ram))
    (hlower : Γ ⊢[PRAAx] le (Target + E_ram) S_full)
    (htrunc : Γ ⊢[PRAAx] le S_unram_all (S_first + E_higher_upper)) :
    Γ ⊢[PRAAx] le Target S_unram_all ⋏ le Target (S_first + E_higher_upper) := by
  have h1 : Γ ⊢[PRAAx] le Target S_unram_all := by
    ipra_le sl hlower + sl hram
  have h2 : Γ ⊢[PRAAx] le Target (S_first + E_higher_upper) := by
    ipra_le sl h1 + sl htrunc
  exact .andI h1 h2

/-! ## Section 3: Higher Prime-Power (`ν ≥ 2`) Support Bounds & Dyadic Geometric Tail Majorant -/

/-- If `2 ≤ ν` and `p^ν ≤ B`, then `p · p ≤ B` and `p ≤ isqrt B`. -/
theorem prime_power_ge_two_base_le_isqrt (p ν B : PTm n)
    (hν : Γ ⊢[PRAAx] le two ν)
    (hpow : Γ ⊢[PRAAx] le (pw p ν) B) :
    Γ ⊢[PRAAx] le (p * p) B ⋏ le p (isqrt B) := by
  have hsq_pw : Γ ⊢[PRAAx] le (p * p) (pw p ν) := by
    ipra_cases (zero_or_succ p) as [hp0, hps] with [hν]
    · exact le_congr ((congrMul hp0 hp0).eqTrans (mul_zero zero)).eqSymm (.eqRefl _) (zero_le _)
    · let Δp : List (Fm PTm n) := (p ≐ succ (pred p)) :: Γ
      change Δp ⊢[PRAAx] _
      have hp1 : Δp ⊢[PRAAx] le one p :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _))
      have hp2 : Δp ⊢[PRAAx] pw p two ≐ p * p :=
        (pw_succ p one).eqTrans (congrMul ((pw_succ p zero).eqTrans
          ((congrMul (pw_zero p) (.eqRefl p)).eqTrans (one_mul p))) (.eqRefl p))
      exact le_congr hp2 (.eqRefl _) (pw_le_pw_exp hp1 hν)
  have hsq : Γ ⊢[PRAAx] le (p * p) B := le_trans hsq_pw hpow
  exact .andI hsq (Isqrt.le_of_sq_le hsq)

/-- If `2 ≤ p`, `p^ν ≤ B`, and `B < 2^{E + 1}`, then `ν ≤ E`. -/
theorem prime_power_ge_two_exp_bound (p ν B E : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hpow : Γ ⊢[PRAAx] le (pw p ν) B)
    (hB : Γ ⊢[PRAAx] lt B (pw two (succ E))) :
    Γ ⊢[PRAAx] le ν E := by
  have h2ν : Γ ⊢[PRAAx] le (pw two ν) (pw p ν) := pw_le_pw ν hp
  have hlt : Γ ⊢[PRAAx] lt (pw two ν) (pw two (succ E)) :=
    lt_of_le_of_lt (le_trans h2ν hpow) hB
  ipra_cases (lt_or_le ν (succ E)) as [hok, hge] with [hlt]
  · exact Order.le_of_lt_succ hok
  · have hcontra := pw_le_pw_exp (le_succ_self one) hge
    exact .botE _ (le_lt_absurd _ hcontra hlt)

/-- **Higher Prime-Power (`ν ≥ 2`) Window Majorant**:
for any nonnegative weight `W(p, ν, x) ≤ W_max` supported on `2 ≤ p`, `2 ≤ ν`, `p^ν ≤ B`
(with `B < 2^{E + 1}`), the double sum `∑_{p < P} ∑_{ν < V} W(p, ν, x)` is at most
`isqrt B · monus E one · W_max`. -/
theorem higher_prime_power_window_majorant (W : PTm 3) (P V B E W_max x : PTm n)
    (hB_hi : Γ ⊢[PRAAx] lt B (pw two (succ E)))
    (hsupp : Γ ⊢[PRAAx] .all (.all (
      lt (var 1) (Syn.shift (Syn.shift P)) ⟶
      lt (var 0) (Syn.shift (Syn.shift V)) ⟶
      (le (inst3 W (var 1) (var 0) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift W_max)) ⋏
        (lt (Syn.shift (Syn.shift (isqrt B))) (var 1) ⟶
          inst3 W (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero) ⋏
        (lt (var 1) two ⟶ inst3 W (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero) ⋏
        (lt (var 0) two ⟶ inst3 W (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero) ⋏
        (lt (Syn.shift (Syn.shift E)) (var 0) ⟶
          inst3 W (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero))))) :
    let tot := ap2 (sumF (oB W)) P (pairT V x)
    Γ ⊢[PRAAx] le tot (isqrt B * monus E one * W_max) := by
  intro tot
  have _ := hB_hi
  have subst_succ_eq_shift : ∀ {k} (t : PTm k), Syn.subst (fun i => var i.succ) t = Syn.shift t :=
    fun _ => rfl
  let rowCap := monus E one * W_max
  ipra_cases (lt_or_le E two) as [hE_lt, hE_ge] with [hsupp]
  · let Δ0 : List (Fm PTm n) := lt E two :: Γ
    have htot0 : Δ0 ⊢[PRAAx] tot ≐ zero := by
      refine sum_zero_of_bounded (oB W) (pairT V x) P (.allI (.impI ?_))
      let p := (var 0 : PTm (n + 1))
      let Δp : List (Fm PTm (n + 1)) := lt p (Syn.shift P) :: Δ0.map Fm.shift
      change Δp ⊢[PRAAx] _
      simp only [shift_pairT]
      refine (oB_at W p (Syn.shift V) (Syn.shift x)).eqTrans ?_
      refine sum_zero_of_bounded (rowB W) (pairT p (Syn.shift x)) (Syn.shift V) (.allI (.impI ?_))
      let ν := (var 0 : PTm (n + 2))
      let Δν : List (Fm PTm (n + 2)) := lt ν (Syn.shift (Syn.shift V)) :: Δp.map Fm.shift
      change Δν ⊢[PRAAx] _
      simp only [shift_pairT]
      have hp_lt : Δν ⊢[PRAAx] lt (Syn.shift p) (Syn.shift (Syn.shift P)) := by
        have h0 := (Prf.hyp0 : Δp ⊢[PRAAx] lt p (Syn.shift P)).shift; simp only [Fm.shift, subst_lt] at h0; exact h0.wk
      have hν_lt : Δν ⊢[PRAAx] lt ν (Syn.shift (Syn.shift V)) := Prf.hyp0
      have hE_lt' : Δν ⊢[PRAAx] lt (Syn.shift (Syn.shift E)) two := by
        have h0 := (Prf.hyp0 : Δ0 ⊢[PRAAx] lt E two).shift.shift
        simp only [Fm.shift, subst_lt, subst_succ_eq_shift, show Syn.shift (two : PTm n) = two by simp [Syn.shift, two, one], show Syn.shift (two : PTm (n + 1)) = two by simp [Syn.shift, two, one]] at h0
        exact h0.wk.wk
      have hw_spec := ((((hsupp.allOpen.allOpen) : _).wk.wk.impE hp_lt).impE hν_lt)
      have hrow_eq : Δν ⊢[PRAAx] inst2 (rowB W) ν (pairT (Syn.shift p) (Syn.shift (Syn.shift x))) ≐
          inst3 W (Syn.shift p) ν (Syn.shift (Syn.shift x)) :=
        Fubini.row_pt W (Syn.shift p) ν (Syn.shift (Syn.shift x))
      ipra_cases (lt_or_le ν two) as [hν_lo, hν_ge] with [hw_spec, hrow_eq, hE_lt']
      · exact hrow_eq.eqTrans (hw_spec.andE₂.andE₂.andE₂.andE₁.impE hν_lo)
      · have hE_ν : _ ⊢[PRAAx] lt (Syn.shift (Syn.shift E)) ν := lt_of_lt_of_le hE_lt' hν_ge
        exact hrow_eq.eqTrans (hw_spec.andE₂.andE₂.andE₂.andE₂.impE hE_ν)
    exact le_congr htot0.eqSymm (.eqRefl _) (zero_le _)
  · let ΔE : List (Fm PTm n) := le two E :: Γ
    change ΔE ⊢[PRAAx] _
    ipra_cases (lt_or_le (isqrt B) two) as [hB_lt, hB_ge] with [hsupp, hE_ge]
    · let Δ1 : List (Fm PTm n) := lt (isqrt B) two :: ΔE
      have htot0 : Δ1 ⊢[PRAAx] tot ≐ zero := by
        refine sum_zero_of_bounded (oB W) (pairT V x) P (.allI (.impI ?_))
        let p := (var 0 : PTm (n + 1))
        let Δp : List (Fm PTm (n + 1)) := lt p (Syn.shift P) :: Δ1.map Fm.shift
        change Δp ⊢[PRAAx] _
        simp only [shift_pairT]
        refine (oB_at W p (Syn.shift V) (Syn.shift x)).eqTrans ?_
        refine sum_zero_of_bounded (rowB W) (pairT p (Syn.shift x)) (Syn.shift V) (.allI (.impI ?_))
        let ν := (var 0 : PTm (n + 2))
        let Δν : List (Fm PTm (n + 2)) := lt ν (Syn.shift (Syn.shift V)) :: Δp.map Fm.shift
        change Δν ⊢[PRAAx] _
        simp only [shift_pairT]
        have hp_lt : Δν ⊢[PRAAx] lt (Syn.shift p) (Syn.shift (Syn.shift P)) := by
          have h0 := (Prf.hyp0 : Δp ⊢[PRAAx] lt p (Syn.shift P)).shift; simp only [Fm.shift, subst_lt] at h0; exact h0.wk
        have hν_lt : Δν ⊢[PRAAx] lt ν (Syn.shift (Syn.shift V)) := Prf.hyp0
        have hB_lt' : Δν ⊢[PRAAx] lt (Syn.shift (Syn.shift (isqrt B))) two := by
          have h0 := (Prf.hyp0 : Δ1 ⊢[PRAAx] lt (isqrt B) two).shift.shift
          simp only [Fm.shift, subst_lt, subst_succ_eq_shift, show Syn.shift (two : PTm n) = two by simp [Syn.shift, two, one], show Syn.shift (two : PTm (n + 1)) = two by simp [Syn.shift, two, one]] at h0
          exact h0.wk.wk
        have hw_spec := (((hsupp.allOpen.allOpen).wk.wk.impE hp_lt).impE hν_lt)
        have hrow_eq : Δν ⊢[PRAAx] inst2 (rowB W) ν (pairT (Syn.shift p) (Syn.shift (Syn.shift x))) ≐
            inst3 W (Syn.shift p) ν (Syn.shift (Syn.shift x)) :=
          Fubini.row_pt W (Syn.shift p) ν (Syn.shift (Syn.shift x))
        ipra_cases (lt_or_le (Syn.shift p) two) as [hp_lo, hp_ge] with [hw_spec, hrow_eq, hB_lt']
        · exact hrow_eq.eqTrans (hw_spec.andE₂.andE₂.andE₁.impE hp_lo)
        · have hB_p : _ ⊢[PRAAx] lt (Syn.shift (Syn.shift (isqrt B))) (Syn.shift p) :=
            lt_of_lt_of_le hB_lt' hp_ge
          exact hrow_eq.eqTrans (hw_spec.andE₂.andE₁.impE hB_p)
      exact le_congr htot0.eqSymm (.eqRefl _) (zero_le _)
    · let Δ2 : List (Fm PTm n) := le two (isqrt B) :: ΔE
      change Δ2 ⊢[PRAAx] _
      -- Bound `∑_{p < P} ∑_{ν < V} W(p, ν, x) ≤ (∑_{p < P} 1_{[2, isqrt B]}(p)) * (monus E one * W_max)`.
      have hrow_le : Δ2 ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
          le (inst2 (oB W) (var 0) (pairT (Syn.shift V) (Syn.shift x)))
             (Syn.shift rowCap * inst2 inBandUnitBody (var 0) (pairT two (Syn.shift (isqrt B))))) := by
        refine .allI (.impI ?_)
        let p := (var 0 : PTm (n + 1))
        let Δp : List (Fm PTm (n + 1)) := lt p (Syn.shift P) :: Δ2.map Fm.shift
        change Δp ⊢[PRAAx] _
        have hp_lt_P : Δp ⊢[PRAAx] lt p (Syn.shift P) := Prf.hyp0
        have hE_ge_p : Δp ⊢[PRAAx] le two (Syn.shift E) := by
          have hs := hE_ge.shift
          simp only [Fm.shift, subst_le, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs
          exact hs.wk
        have hoB : Δp ⊢[PRAAx] inst2 (oB W) p (pairT (Syn.shift V) (Syn.shift x)) ≐
            ap2 (sumF (rowB W)) (Syn.shift V) (pairT p (Syn.shift x)) :=
          oB_at W p (Syn.shift V) (Syn.shift x)
        have hpInd : Δp ⊢[PRAAx] inst2 inBandUnitBody p (pairT two (Syn.shift (isqrt B))) ≐
            inBandInd two (Syn.shift (isqrt B)) p :=
          inBandUnitBody_at p two (Syn.shift (isqrt B))
        ipra_cases (lt_or_le p two) as [hp_lo, hp_ge] with [hp_lt_P, hE_ge_p, hoB, hpInd]
        · let Δp1 : List (Fm PTm (n + 1)) := lt p two :: Δp
          change Δp1 ⊢[PRAAx] _
          have hrow0 : Δp1 ⊢[PRAAx] ap2 (sumF (rowB W)) (Syn.shift V) (pairT p (Syn.shift x)) ≐ zero := by
            refine sum_zero_of_bounded (rowB W) (pairT p (Syn.shift x)) (Syn.shift V) (.allI (.impI ?_))
            let ν := (var 0 : PTm (n + 2))
            let Δν : List (Fm PTm (n + 2)) := lt ν (Syn.shift (Syn.shift V)) :: Δp1.map Fm.shift
            change Δν ⊢[PRAAx] _
            simp only [shift_pairT]
            have hpt : Δν ⊢[PRAAx] inst2 (rowB W) ν (pairT (Syn.shift p) (Syn.shift (Syn.shift x))) ≐
                inst3 W (Syn.shift p) ν (Syn.shift (Syn.shift x)) :=
              Fubini.row_pt W (Syn.shift p) ν (Syn.shift (Syn.shift x))
            have hp_lt' : Δν ⊢[PRAAx] lt (Syn.shift p) (Syn.shift (Syn.shift P)) := by
              have hs := hp_lt_P.shift; simp only [Fm.shift, subst_lt] at hs; exact hs.wk
            have hp_lo' : Δν ⊢[PRAAx] lt (Syn.shift p) two := by
              have hs := hp_lo.shift; simp only [Fm.shift, subst_lt, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hs; exact hs.wk
            have hsp := ((hsupp.allOpen.allOpen.wk.wk.wk).impE hp_lt').impE Prf.hyp0
            exact hpt.eqTrans (hsp.andE₂.andE₂.andE₁.impE hp_lo')
          exact le_congr (hoB.eqTrans hrow0).eqSymm (.eqRefl _) (zero_le _)
        · ipra_cases (lt_or_le (Syn.shift (isqrt B)) p) as [hp_hi, hp_le]
            with [hp_lt_P, hE_ge_p, hoB, hpInd, hp_ge]
          · let Δp2 : List (Fm PTm (n + 1)) := lt (Syn.shift (isqrt B)) p :: le two p :: Δp
            change Δp2 ⊢[PRAAx] _
            have hrow0 : Δp2 ⊢[PRAAx] ap2 (sumF (rowB W)) (Syn.shift V) (pairT p (Syn.shift x)) ≐ zero := by
              refine sum_zero_of_bounded (rowB W) (pairT p (Syn.shift x)) (Syn.shift V) (.allI (.impI ?_))
              let ν := (var 0 : PTm (n + 2))
              let Δν : List (Fm PTm (n + 2)) := lt ν (Syn.shift (Syn.shift V)) :: Δp2.map Fm.shift
              change Δν ⊢[PRAAx] _
              simp only [shift_pairT]
              have hpt : Δν ⊢[PRAAx] inst2 (rowB W) ν (pairT (Syn.shift p) (Syn.shift (Syn.shift x))) ≐
                  inst3 W (Syn.shift p) ν (Syn.shift (Syn.shift x)) :=
                Fubini.row_pt W (Syn.shift p) ν (Syn.shift (Syn.shift x))
              have hp_lt' : Δν ⊢[PRAAx] lt (Syn.shift p) (Syn.shift (Syn.shift P)) := by
                have hs := hp_lt_P.shift; simp only [Fm.shift, subst_lt] at hs; exact hs.wk
              have hp_hi' : Δν ⊢[PRAAx] lt (Syn.shift (Syn.shift (isqrt B))) (Syn.shift p) := by
                have hs := hp_hi.shift; simp only [Fm.shift, subst_lt] at hs; exact hs.wk
              have hsp := ((hsupp.allOpen.allOpen.wk.wk.wk.wk).impE hp_lt').impE Prf.hyp0
              exact hpt.eqTrans (hsp.andE₂.andE₁.impE hp_hi')
            exact le_congr (hoB.eqTrans hrow0).eqSymm (.eqRefl _) (zero_le _)
          · -- Active row `2 ≤ p ≤ isqrt B`: `inBandInd two (isqrt B) p = 1`.
            let Δp3 : List (Fm PTm (n + 1)) := le p (Syn.shift (isqrt B)) :: le two p :: Δp
            change Δp3 ⊢[PRAAx] _
            have hp_one : Δp3 ⊢[PRAAx]
                inst2 inBandUnitBody p (pairT two (Syn.shift (isqrt B))) ≐ one :=
              hpInd.eqTrans ((congrMul (leInd_of_le hp_ge) (leInd_of_le hp_le)).eqTrans (one_mul one))
            -- Termwise bound over `ν < V`: `W(p, ν, x) ≤ W_max * 1_{[2, E]}(ν)`.
            have hν_le : Δp3 ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift V)) ⟶
                le (inst2 (rowB W) (var 0) (pairT (Syn.shift p) (Syn.shift (Syn.shift x))))
                   (Syn.shift (Syn.shift W_max) *
                    inst2 inBandUnitBody (var 0) (pairT two (Syn.shift (Syn.shift E))))) := by
              refine .allI (.impI ?_)
              let ν := (var 0 : PTm (n + 2))
              let Δν : List (Fm PTm (n + 2)) := lt ν (Syn.shift (Syn.shift V)) :: Δp3.map Fm.shift
              change Δν ⊢[PRAAx] _
              have hpt : Δν ⊢[PRAAx] inst2 (rowB W) ν (pairT (Syn.shift p) (Syn.shift (Syn.shift x))) ≐
                  inst3 W (Syn.shift p) ν (Syn.shift (Syn.shift x)) :=
                Fubini.row_pt W (Syn.shift p) ν (Syn.shift (Syn.shift x))
              have hνInd : Δν ⊢[PRAAx] inst2 inBandUnitBody ν (pairT two (Syn.shift (Syn.shift E))) ≐
                  inBandInd two (Syn.shift (Syn.shift E)) ν :=
                inBandUnitBody_at ν two (Syn.shift (Syn.shift E))
              have hp_lt' : Δν ⊢[PRAAx] lt (Syn.shift p) (Syn.shift (Syn.shift P)) := by
                have hs := hp_lt_P.shift; simp only [Fm.shift, subst_lt] at hs; exact hs.wk
              have hsp := ((hsupp.allOpen.allOpen.wk.wk.wk.wk).impE hp_lt').impE Prf.hyp0
              ipra_cases (lt_or_le ν two) as [hν_lo, hν_ge] with [hpt, hνInd, hsp]
              · have hz := hpt.eqTrans (hsp.andE₂.andE₂.andE₂.andE₁.impE hν_lo)
                exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
              · ipra_cases (lt_or_le (Syn.shift (Syn.shift E)) ν) as [hν_hi, hν_leE]
                  with [hpt, hνInd, hsp, hν_ge]
                · have hz := hpt.eqTrans (hsp.andE₂.andE₂.andE₂.andE₂.impE hν_hi)
                  exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
                · have hν_one : _ ⊢[PRAAx]
                      inst2 inBandUnitBody ν (pairT two (Syn.shift (Syn.shift E))) ≐ one :=
                    hνInd.eqTrans ((congrMul (leInd_of_le hν_ge) (leInd_of_le hν_leE)).eqTrans (one_mul one))
                  have hmax := hsp.andE₁
                  exact le_congr hpt.eqSymm
                    ((congrMul (.eqRefl _) hν_one).eqTrans (Common.mul_one_right _)).eqSymm hmax
            have hν_sum := sum_le_scaled_sum (rowB W) inBandUnitBody
              (Syn.shift W_max) (Syn.shift V) (pairT p (Syn.shift x))
              (pairT two (Syn.shift E)) (by
                simpa only [shift_pairT, show Syn.shift (two : PTm (n + 1)) = two by simp [Syn.shift]] using hν_le)
            have hν_cnt := sum_inBandInd_le_width (Γ := Δp3) two (Syn.shift E) (Syn.shift V) hE_ge_p
            have hwidth_E : Δp3 ⊢[PRAAx] monus (succ (Syn.shift E)) two ≐ monus (Syn.shift E) one :=
              succ_monus_succ (Syn.shift E) one
            have hrow_bd : Δp3 ⊢[PRAAx] le (ap2 (sumF (rowB W)) (Syn.shift V) (pairT p (Syn.shift x)))
                (Syn.shift rowCap) := by
              have h1 := le_trans hν_sum (mul_le_mul_left (Syn.shift W_max)
                (le_congr (.eqRefl _) hwidth_E hν_cnt))
              have hcap_s : Syn.shift rowCap = monus (Syn.shift E) one * Syn.shift W_max := by
                simp [rowCap, Syn.shift, one]
              rw [hcap_s]
              ipra_le sl h1
            exact le_congr hoB.eqSymm
              ((congrMul (.eqRefl _) hp_one).eqTrans (Common.mul_one_right _)).eqSymm hrow_bd
      have hp_sum : Δ2 ⊢[PRAAx] le tot (rowCap * ap2 (sumF inBandUnitBody) P (pairT two (isqrt B))) :=
        sum_le_scaled_sum (oB W) inBandUnitBody rowCap P (pairT V x)
          (pairT two (isqrt B)) (by
            simpa only [shift_pairT, show Syn.shift (two : PTm n) = two by simp [Syn.shift]] using hrow_le)
      have hp_cnt := sum_inBandInd_le_width (Γ := Δ2) two (isqrt B) P hB_ge
      have hp_w : Δ2 ⊢[PRAAx] le (monus (succ (isqrt B)) two) (isqrt B) := by
        have e1 : Δ2 ⊢[PRAAx] monus (succ (isqrt B)) two ≐ monus (isqrt B) one :=
          succ_monus_succ (isqrt B) one
        exact le_congr e1.eqSymm (.eqRefl _) (Common.monus_le_self (isqrt B) one)
      have hfinal := le_trans hp_sum (mul_le_mul_left rowCap (le_trans hp_cnt hp_w))
      dsimp only [rowCap] at hfinal
      ipra_le sl hfinal

/-- **Dyadic Higher-Power Band Geometric Tail Majorant**:
for any per-band remainder terms `b_j` (`j < J`) satisfying `2^j · b_j ≤ a + (j + 1) · b`
(cleared over `2^J`: `2^J · b_j ≤ 2^{J - j} · (a + (j + 1) · b)`), the accumulated sum
`∑_{j < J} 2^{J - j} · (a + (j + 1) · b)` equals `a · Gs J + b · Rs J` and is bounded by
`2^J · (2 a + 4 b)` uniformly in `J`. -/
theorem dyadic_higher_power_band_tail (a b J : PTm n) :
    Γ ⊢[PRAAx] le (a * Gs J + b * Rs J) (pw two J * (two * a + num 4 * b)) := by
  have h := band_sum (Γ := Γ) a b J
  ipra_le sl h

end LeanProofs.IPRA.AnalyticNumberTheory.DilationAveragedPrimeConverse
