import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapAssembly
import IPRADerivations.Foundations.PowerTactics

/-!
# Products of two germ families in the format of the germ inputs of the continuation

The germs asked by the continuation are those of a product `Ω·W` (`ModelJoinTop`, section 5: `W`
the weighted rational model, `Ω = 2^(−ν)·2^(rs)/(φ·s(s − 1))`). For two germ families `G`, `H` in
the variables `(stage, demand, datum)`, both of the degree `d = degreeProgram` of the continuation,

  `productProgram G H (t,p,x) = AnchorGermProduct.truncatedProduct G(t,p,x) H(t,p,x) d d d`:

the exact product of degree `2d` truncated to the degree `d`. This module derives the germ inputs
of the continuation for `productProgram G H` from inputs on the two factors.

For arbitrary terms (`G`, `H` of length `d + 1`, `|G| ≤ Ag`, `|H| ≤ Ah` on the disk `|ζ| ≤ R`,
`2r ≤ R`, and the guard `d·Ag·Ah·2^e ≤ 2^(d+1)`):

* `product_cap_at`, `product_radius_cap`: `|truncatedProduct G H d d d| ≤ Aq` on `|ζ| ≤ r` for every
  `Aq ≥ Ag·Ah + 1`. The cap does not grow with the degree: the discarded tail is at most `2^(−e)`
  by the guard (`AnchorGermTruncation.truncation_close`);
* `unit_of_wide`: a cap on `|ζ| ≤ 64` is a cap on the unit disk;
* `productStageBody`, `product_wide_stage`: at one stage `t`, for the demand `k` of the stage `t+1`
  and `p = D(t,k,x)`, with the degrees `d` of `(t,p)` and `d'` of `(t+1,k)`: the lengths of the
  four germs, their caps `Ag`, `Ah` on `|ζ| ≤ 64`, `2(Ag + Ah) ≤ 2^b`, the overlaps of `G` and of
  `H` with error `2^(−(k+3+b))`, the guards `d·Ag·Ah·2^(k+4) ≤ 2^(d+1)` and
  `d'·Ag·Ah·2^(k+4) ≤ 64^(d'+1)`, and `Ag·Ah + 1 ≤ cap(t,x)` give
  `wideGermInputs (productProgram G H) cap D t k x`. The guard of the low degree `d' = ⌊k/5⌋ ∸ 1`
  uses the full ratio of the radii (`ModelJoinTruncation.product_overlap_sharp`): with the factor
  `1/2` per degree of `AnchorGermProduct.product_overlap` it could not hold;
* `productPathInputs`, `product_wide_on_schedule`: the same at the stages `0 < t < T` of the
  backward schedule, in the form of the hypothesis `germsPos`;
* `product_final_germ`: the length, the canonical coefficients and the cap `B` on `|ζ| ≤ 4` of the
  product at the last stage, from the caps of the factors on `|ζ| ≤ 8`, a guard and
  `Ag·Ah + 1 ≤ B`.

Not proved here: every item of `productStageBody` and every hypothesis of `product_final_germ` is a
hypothesis. Nothing is assumed about what the factors are germs of.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ChartDictionaryGerms (productTable subst_productTable product_table_length)
open AnchorGermTruncation (truncatedTable subst_truncatedTable truncation_close)
open AnchorGermProduct (truncatedProduct product_length product_canonical wide_product_cap)
open ModelJoinTruncation (product_overlap_sharp)
open WideCapAssembly (wideGermInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The program -/

theorem subst_truncatedProduct {k : ℕ} (τ : Fin n → PTm k) (G H N M d : PTm n) :
    Syn.subst τ (truncatedProduct G H N M d) =
      truncatedProduct (Syn.subst τ G) (Syn.subst τ H) (Syn.subst τ N) (Syn.subst τ M) (Syn.subst τ d) := by
  simp [truncatedProduct, subst_truncatedTable, subst_productTable]

/-- The product of two germ families, truncated to the degree of the continuation. -/
def productProgram (G H : PTm 3) : PTm 3 :=
  truncatedProduct G H degreeProgram degreeProgram degreeProgram

theorem product_program_at (G H : PTm 3) (t p x : PTm n) :
    inst3 (productProgram G H) t p x =
      truncatedProduct (inst3 G t p x) (inst3 H t p x) (inst3 degreeProgram t p x)
        (inst3 degreeProgram t p x) (inst3 degreeProgram t p x) := by
  simp only [productProgram, inst3, subst_truncatedProduct]

/-! ### The cap of a truncated product -/

/-- **The truncated product at a point of `|ζ| ≤ r`**, from the caps of the factors on `|ζ| ≤ R`,
`2r ≤ R`, and the guard `d·Ag·Ah·2^e ≤ 2^(d+1)`: at most `Aq` for every `Aq ≥ Ag·Ah + 1`. -/
theorem product_cap_at (G H d e Ag Ah Aq r R w : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wG : Γ ⊢[PRAAx] diskCap G R one Ag one) (wH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (guard : Γ ⊢[PRAAx] le (monus (d+d) d*(Ag*Ah)*unit e) ((one*one)*unit (succ d)))
    (hA : Γ ⊢[PRAAx] le (Ag*Ah+one) Aq) (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] bounded (evaluate (truncatedProduct G H d d d) w) Aq one := by
  have h11 : Γ ⊢[PRAAx] le one (one*one : PTm n) := positive_product _ _ (le_refl one) (le_refl one)
  have hU := unit_positive (Γ := Γ) e
  have wide := wide_product_cap G H d d R Ag Ah one one hG hH (le_refl one) (le_refl one) wG wH
  have close := truncation_close (productTable G H d d) (d+d) d w (Ag*Ah) (one*one) r R e
    (product_table_length G H d d) (GaussianRationalPolynomialProduct.product_canonical G H d d)
    (le_add_right d d) h11 hr hR wide guard hw
  have hrR : Γ ⊢[PRAAx] le r R := by ipra_le! with [hR]
  have base : Γ ⊢[PRAAx] bounded (evaluate (productTable G H d d) w) ((Ag*Ah)*unit e) (unit e) :=
    bounded_radius_mono _ (Ag*Ah) (one*one) ((Ag*Ah)*unit e) (unit e) h11 hU
      (le_of_eq_add (d := zero) (by ipra_ring))
      (disk_cap_at _ _ _ _ _ w wide (bounded_radius_mono_one hrR hw))
  have sum : Γ ⊢[PRAAx] bounded (evaluate (truncatedProduct G H d d d) w) (one+(Ag*Ah)*unit e) (unit e) :=
    norm_from_distance_same hU (distance_symmetric _ _ _ _ hU close) base
  have h1 : Γ ⊢[PRAAx] le ((one+(Ag*Ah)*unit e)*one) ((Ag*Ah+one)*unit e) := by ipra_le! with [hU]
  exact bounded_radius_mono _ _ _ _ _ hU (le_refl one) (le_trans h1 (mul_le_mul_right (unit e) hA)) sum

/-- **The cap of a truncated product** on `|ζ| ≤ r`. -/
theorem product_radius_cap (G H d e Ag Ah Aq r R : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wG : Γ ⊢[PRAAx] diskCap G R one Ag one) (wH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (guard : Γ ⊢[PRAAx] le (monus (d+d) d*(Ag*Ah)*unit e) ((one*one)*unit (succ d)))
    (hA : Γ ⊢[PRAAx] le (Ag*Ah+one) Aq) :
    Γ ⊢[PRAAx] diskCap (truncatedProduct G H d d d) r one Aq one := by
  unfold diskCap
  ipra_enter [hw] with [hG, hH, hr, hR, wG, wH, guard, hA] using [subst_length, subst_diskCap, subst_unit,
    subst_truncatedProduct]
  exact product_cap_at _ _ _ _ _ _ _ _ _ (var 0) hG hH hr hR wG wH guard hA hw

/-- A cap on `|ζ| ≤ 64` is a cap on the unit disk, with any larger bound. -/
theorem unit_of_wide (C A A' : PTm n) (hA : Γ ⊢[PRAAx] le A A')
    (h : Γ ⊢[PRAAx] diskCap C (num 64) one A one) : Γ ⊢[PRAAx] diskCap C one one A' one := by
  unfold diskCap
  ipra_enter [hw] with [hA, h] using [subst_diskCap, PTm.subst_num]
  exact bounded_radius_mono_one hA (disk_cap_at _ _ _ _ _ (var 0) h (bounded_radius_mono_one (by ipra_pos) hw))

/-! ### One stage -/

/-- The inputs on the two factors at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: lengths, caps `Ag`, `Ah` on `|ζ| ≤ 64` of the four germs, `2(Ag + Ah) ≤ 2^b`, the
overlaps of the factors with error `2^(−(k+3+b))`, the guards at `e = k + 4` (base `2` for the
degree of the stage `t`, base `64` for the degree of the stage `t+1`), and `Ag·Ah + 1 ≤ cap(t,x)`. -/
def productStageBody (G H : PTm 3) (cap : PTm 2) (D : PR 3) (Ag Ah b t k x : PTm n) : Fm PTm n :=
  ((length (inst3 G t (ap3 D t k x) x) ≐ succ (inst3 degreeProgram t (ap3 D t k x) x)) ⋏
    (length (inst3 H t (ap3 D t k x) x) ≐ succ (inst3 degreeProgram t (ap3 D t k x) x)) ⋏
    (length (inst3 G (succ t) k x) ≐ succ (inst3 degreeProgram (succ t) k x)) ⋏
    (length (inst3 H (succ t) k x) ≐ succ (inst3 degreeProgram (succ t) k x))) ⋏
  (diskCap (inst3 G t (ap3 D t k x) x) (num 64) one Ag one ⋏
    diskCap (inst3 H t (ap3 D t k x) x) (num 64) one Ah one ⋏
    diskCap (inst3 G (succ t) k x) (num 64) one Ag one ⋏
    diskCap (inst3 H (succ t) k x) (num 64) one Ah one) ⋏
  (le (two*(Ag+Ah)) (unit b) ⋏
    chartOverlap (inst3 G (succ t) k x) (inst3 G t (ap3 D t k x) x) (succ (k+two)+b) ⋏
    chartOverlap (inst3 H (succ t) k x) (inst3 H t (ap3 D t k x) x) (succ (k+two)+b)) ⋏
  (le (monus (inst3 degreeProgram t (ap3 D t k x) x+inst3 degreeProgram t (ap3 D t k x) x)
        (inst3 degreeProgram t (ap3 D t k x) x)*(Ag*Ah)*unit (succ (succ (k+two))))
      ((one*one)*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
    le (monus (inst3 degreeProgram (succ t) k x+inst3 degreeProgram (succ t) k x)
        (inst3 degreeProgram (succ t) k x)*(Ag*Ah)*unit (succ (succ (k+two))))
      ((one*one)*pw (num 64) (succ (inst3 degreeProgram (succ t) k x))) ⋏
    le (Ag*Ah+one) (inst2 cap t x))

/-- **The wide germ inputs of the truncated product of two germ families at one stage.** -/
theorem product_wide_stage (G H : PTm 3) (cap : PTm 2) (D : PR 3) (Ag Ah b t k x : PTm n)
    (body : Γ ⊢[PRAAx] productStageBody G H cap D Ag Ah b t k x) :
    Γ ⊢[PRAAx] wideGermInputs (productProgram G H) cap D t k x := by
  have lens := body.andE₁
  have caps := body.andE₂.andE₁
  have ovs := body.andE₂.andE₂.andE₁
  have guards := body.andE₂.andE₂.andE₂
  have h64 : Γ ⊢[PRAAx] le (two*num 32) (num 64 : PTm n) := le_of_eq_add (d := zero) (by ipra_ring)
  have h2 : Γ ⊢[PRAAx] le (two*one) (num 64 : PTm n) := le_of_eq_add (d := num 62) (by ipra_ring)
  have hcap := product_radius_cap _ _ _ (succ (succ (k+two))) Ag Ah (inst2 cap t x) (num 32) (num 64)
    lens.andE₁ lens.andE₂.andE₁ (by ipra_pos) h64 caps.andE₁ caps.andE₂.andE₁ guards.andE₁ guards.andE₂.andE₂
  have hov := product_overlap_sharp _ _ (inst3 degreeProgram (succ t) k x) _ _
    (inst3 degreeProgram t (ap3 D t k x) x) (Ag+Ah) b (k+two) (num 64) (num 64) Ag Ah
    lens.andE₂.andE₂.andE₁ lens.andE₂.andE₂.andE₂ lens.andE₁ lens.andE₂.andE₁
    (unit_of_wide _ Ag (Ag+Ah) (le_add_right Ag Ah) caps.andE₂.andE₂.andE₁)
    (unit_of_wide _ Ah (Ag+Ah) (le_of_eq_add (d := Ag) (by ipra_ring)) caps.andE₂.andE₁)
    ovs.andE₁ ovs.andE₂.andE₁ ovs.andE₂.andE₂ (by ipra_pos) (le_of_eq_add (d := zero) (by ipra_ring)) h2
    caps.andE₂.andE₂.andE₁ caps.andE₂.andE₂.andE₂ caps.andE₁ caps.andE₂.andE₁
    guards.andE₂.andE₁ guards.andE₁
  simp only [wideGermInputs]
  rw [product_program_at, product_program_at]
  exact .andI (product_length _ _ _ _ _) (.andI (product_canonical _ _ _ _ _ _)
    (.andI hcap (.andI (product_length _ _ _ _ _) hov)))

/-! ### The positive stages of the schedule -/

/-- The inputs on the two factors at every stage `0 < t < T` of the backward schedule. -/
def productPathInputs (G H : PTm 3) (cap : PTm 2) (D : PR 3) (Ag Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    productStageBody G H cap D (Syn.shift Ag) (Syn.shift Ah) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The wide germ inputs of the truncated product at the positive stages of the schedule.** -/
theorem product_wide_on_schedule (G H : PTm 3) (cap : PTm 2) (D : PR 3) (Ag Ah b T P x : PTm n)
    (path : Γ ⊢[PRAAx] productPathInputs G H cap D Ag Ah b T P x) :
    Γ ⊢[PRAAx] onSchedule T (lt zero (var 0) ⟶
      wideGermInputs (productProgram G H) cap D (var 0)
        (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) := by
  unfold onSchedule
  exact .allI (.impI (.impI (product_wide_stage G H cap D _ _ _ (var 0) _ (Syn.shift x)
    ((path.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0))))

/-! ### The last stage -/

/-- **The germ of the last stage**: length, canonical coefficients and the cap `B` on `|ζ| ≤ 4` of
the truncated product, from the caps of the factors on `|ζ| ≤ 8`. -/
theorem product_final_germ (G H : PTm 3) (T P x B Ag Ah e : PTm n)
    (hG : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hH : Γ ⊢[PRAAx] length (inst3 H T P x) ≐ succ (inst3 degreeProgram T P x))
    (wG : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 8) one Ag one)
    (wH : Γ ⊢[PRAAx] diskCap (inst3 H T P x) (num 8) one Ah one)
    (guard : Γ ⊢[PRAAx] le (monus (inst3 degreeProgram T P x+inst3 degreeProgram T P x)
        (inst3 degreeProgram T P x)*(Ag*Ah)*unit e) ((one*one)*unit (succ (inst3 degreeProgram T P x))))
    (hB : Γ ⊢[PRAAx] le (Ag*Ah+one) B) :
    Γ ⊢[PRAAx]
      (length (inst3 (productProgram G H) T P x) ≐ succ (inst3 degreeProgram T P x)) ⋏
      canonicalCoefficients (inst3 (productProgram G H) T P x) (inst3 degreeProgram T P x)
        (succ (inst3 degreeProgram T P x)) ⋏
      diskCap (inst3 (productProgram G H) T P x) (num 4) one B one := by
  rw [product_program_at]
  exact .andI (product_length _ _ _ _ _) (.andI (product_canonical _ _ _ _ _ _)
    (product_radius_cap _ _ _ e Ag Ah B (num 4) (num 8) hG hH (by ipra_pos)
      (le_of_eq_add (d := zero) (by ipra_ring)) wG wH guard hB))

#print axioms product_radius_cap
#print axioms product_wide_stage
#print axioms product_wide_on_schedule
#print axioms product_final_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinProduct
