import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveCycleCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootConjugateComplement

/-! Finite Fourier orthogonality of the actual sampled additive phases. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterAdditiveGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open MetricTactics (distance_zero_of_bounded bounded_of_distance_zero)
open QSumTactics (qsum_distance_bounded)
open CharacterAdditiveCycleCancellation (additiveCycle identity_additive_cycle nonidentity_additive_cycle_bound)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (root_inner_product innerProductBudget conjugateBudget)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def frequency (h a b : PTm n) : PTm n := a+monus h b
ipra_subst frequency

def data (p h a b : PTm n) : PTm n := pairT (pairT p h) (pairT a b)
ipra_subst data

def body : PTm 2 :=
  let x := var 1
  let k := var 0
  let p := fstT (fstT x)
  let h := sndT (fstT x)
  let a := fstT (sndT x)
  let b := sndT (sndT x)
  qmul (rootSample p h (rem (a*k) h)) (point (rootSample p h (rem (b*k) h)))

def gram (p h a b : PTm n) : PTm n := sum body h (data p h a b)

theorem row_at (p h a b k : PTm n) :
    Γ ⊢[PRAAx] inst2 body k (data p h a b) ≐
      qmul (rootSample p h (rem (a*k) h)) (point (rootSample p h (rem (b*k) h))) := by
  let x := data p h a b
  have hp : Γ ⊢[PRAAx] fstT (fstT x) ≐ p := by ipra_pair_simp using [x, data]
  have hh : Γ ⊢[PRAAx] sndT (fstT x) ≐ h := by ipra_pair_simp using [x, data]
  have ha : Γ ⊢[PRAAx] fstT (sndT x) ≐ a := by ipra_pair_simp using [x, data]
  have hb : Γ ⊢[PRAAx] sndT (sndT x) ≐ b := by ipra_pair_simp using [x, data]
  change Γ ⊢[PRAAx] inst2 body k x ≐ _
  simp only [body, inst2, subst_rootSample, subst_qmul, subst_point, subst_ap2, subst_fstT,
    subst_sndT, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply qmul_congr
  · ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [hp, hh, congrAp2 remF (congrMul ha (.eqRefl k)) hh]
  · apply point_congr
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [hp, hh, congrAp2 remF (congrMul hb (.eqRefl k)) hh]

private theorem difference_mod (h a b k : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] rem (rem (a*k) h+monus h (rem (b*k) h)) h ≐ rem (frequency h a b*k) h := by
  have hpos := Common.pos_of_one_le hh
  have qa := div_mod_at (x := a*k) hpos
  have qb := div_mod_at (x := b*k) hpos
  have bSplit := eq_add_of_le (le_of_lt hb)
  have remSplit := eq_add_of_le (le_of_lt qb.andE₂)
  apply Prf.eqSymm
  refine rem_eq_of_eq (k₁ := succ (quo (b*k) h)) (k₂ := quo (a*k) h+k) hpos ?_
  unfold frequency
  ipra_lc natEq qa.andE₁ - natEq qb.andE₁ - 𝔞 k * natEq bSplit + natEq remSplit

private theorem gram_row (p h a b k s : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hb : Γ ⊢[PRAAx] lt b h) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (inst2 body k (data p h a b))
      (inst2 CharacterAdditiveCycleCancellation.body k (CharacterAdditiveCycleCancellation.data p h (frequency h a b)))
      innerProductBudget (unit s) := by
  let u := rem (a*k) h
  let v := rem (b*k) h
  have pos := Common.pos_of_one_le hh
  have red : Γ ⊢[PRAAx] rootSample p h (rem (u+monus h v) h) ≐ rootSample p h (rem (frequency h a b*k) h) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl h, difference_mod h a b k hh hb]
  have read := CharacterAdditiveCycleCancellation.row_at (Γ := Γ) p h (frequency h a b) k
  exact distance_congr (row_at p h a b k).eqSymm (red.eqTrans read.eqSymm) (.eqRefl _) (.eqRefl _)
    (root_inner_product p h u v s hh (div_mod_at (x := a*k) pos).andE₂ (div_mod_at (x := b*k) pos).andE₂ hp)

/-- A Gram entry of the actual sampled phases is close to the actual
additive cycle at the difference of its row and column. -/
theorem gram_cycle (p h a b s : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hb : Γ ⊢[PRAAx] lt b h) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (gram p h a b) (additiveCycle p h (frequency h a b))
      (h*innerProductBudget) (unit s) := by
  refine qsum_distance_bounded body CharacterAdditiveCycleCancellation.body h (data p h a b)
    (CharacterAdditiveCycleCancellation.data p h (frequency h a b)) innerProductBudget (unit s) (unit_positive s) ?_
  ipra_enter [_live] with [hh, hb, hp] using [subst_data, CharacterAdditiveCycleCancellation.subst_data, subst_frequency,
    innerProductBudget, conjugateBudget, cyclicProductBudget, CharacterRootComplement.complementProductBudget,
    CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget, pw, subst_ap2,
    phasePrecisionFloor, PTm.subst_num, unit]
  exact gram_row (Syn.shift p) (Syn.shift h) (Syn.shift a) (Syn.shift b) (var 0) (Syn.shift s) hh hb hp

private theorem diagonal_frequency (h a : PTm n) (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] lt a h) :
    Γ ⊢[PRAAx] rem (frequency h a a) h ≐ zero := by
  have zeroClass : Γ ⊢[PRAAx] frequency h a a ≐ h*one+zero := by
    unfold frequency
    ipra_lc -natEq (eq_add_of_le (le_of_lt ha))
  exact (congrAp2 remF zeroClass (.eqRefl h)).eqTrans
    ((rem_add_mul (Common.pos_of_one_le hh) one zero).eqTrans (rem_zero h))

private theorem distinct_frequency (h a b : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b h) (hne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] le one (rem (frequency h a b) h) := by
  apply OrderTactics.one_le_of_ne_zero
  refine .impI ?_
  let t := frequency h a b
  let Δ := (rem t h ≐ zero) :: Γ
  have pos : Δ ⊢[PRAAx] h ≐ succ (pred h) := Common.pos_of_one_le hh.wk
  have x : Δ ⊢[PRAAx] t+b ≐ h*one+a := by
    unfold t frequency
    ipra_lc -natEq (eq_add_of_le (le_of_lt hb.wk))
  have y : Δ ⊢[PRAAx] rem t h ≐ rem zero h := (show Δ ⊢[PRAAx] rem t h ≐ zero from Prf.hyp0).eqTrans (rem_zero h).eqSymm
  have left := (congrAp2 remF x (.eqRefl h)).eqTrans ((rem_add_mul pos one a).eqTrans (rem_small pos ha.wk))
  have right := (rem_add_congr pos y (.eqRefl (rem b h))).eqTrans
    ((congrAp2 remF (zero_add b) (.eqRefl h)).eqTrans (rem_small pos hb.wk))
  exact .impE hne.wk (left.eqSymm.eqTrans right)

/-- The diagonal Gram entry is close to the modulus, at the original
clock and with no replacement of the sampled phase rows. -/
theorem gram_diagonal (p h a s : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] lt a h) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (gram p h a a) (naturalPoint h) (h*innerProductBudget) (unit s) :=
  distance_congr (.eqRefl _) (identity_additive_cycle p h (frequency h a a) hh (diagonal_frequency h a hh ha))
    (.eqRefl _) (.eqRefl _) (gram_cycle p h a a s hh ha hp)

/-- The off-diagonal Gram entry has a uniform dyadic cancellation bound. -/
theorem gram_off_diagonal (p h a b s : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b h) (hne : Γ ⊢[PRAAx] neg (a ≐ b))
    (hs : Γ ⊢[PRAAx] le (separationPrecision h) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] bounded (gram p h a b) (h*innerProductBudget+h*cyclicProductBudget*separationDenominator h) (unit s) := by
  have hU := unit_positive (Γ := Γ) s
  have close := gram_cycle p h a b s hh hb hp
  have small := nonidentity_additive_cycle_bound p h (frequency h a b) s hh (distinct_frequency h a b hh ha hb hne) hs hp
  exact bounded_of_distance_zero hU (distance_triangle_same _ _ qzero _ _ _ hU close (distance_zero_of_bounded hU small))

#print axioms gram_diagonal
#print axioms gram_off_diagonal
#print axioms gram_cycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterAdditiveGram
