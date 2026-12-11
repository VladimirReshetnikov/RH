import IPRADerivations.Analysis.Gamma.Zeta.Dirichlet.Tails.GaussianGammaZetaDirichletBlock
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianWeightedSumTransfer
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev
import IPRADerivations.Core.InductTactics

/-! The harmonic-shell bound on the actual native Dirichlet samples,
with their finite-precision error kept on the original row clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalSampleBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open Harmonic (S hB)
open GammaEulerMesh (factorial_positive factorial_quotient)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianEulerPositiveScalingConstant (inverseF inverseData)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianGammaZetaDirichletRowDecay (block block_positive row_decay subst_block)
open GaussianGammaZetaDirichletBlock (value block_succ)
open GaussianGammaZetaMellinDampedImproper (dirichletBody parameters dirichlet_at subst_parameters)
open GaussianNamedFiniteSumFamily (body finite term_at)
open GaussianNamedFiniteSumFamilyRange (rangeBody range_row_at finite_split)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeWindowTowerTailSumTransfer (weightedRows weighted_sum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Source" => GaussianEulerIntegralGammaIdentification.source
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem normalized_row (p z R B A h j L : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A) (lower : Γ ⊢[PRAAx] le (block A h) j)
    (upper : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] bounded (ap2 inverseF p (inverseData (shifted z B) B j one))
      (unit p*quo (fact L) j+num 3*(fact L*unit h)) (fact L*unit h*unit p) := by
  let F := fact L
  let H := unit h
  let U := unit p
  have hj := le_trans (block_positive A h) lower
  have hH := unit_positive (Γ := Γ) h
  have hU := unit_positive (Γ := Γ) p
  have hF := factorial_positive (Γ := Γ) L
  have clear := factorial_quotient j L hj upper
  refine bounded_radius_mono _ _ _ _ _
    (positive_product _ _ (positive_product _ _ hj hH) hU)
    (positive_product _ _ (positive_product _ _ hF hH) hU) ?_
    (row_decay p z R B A h j hz lower)
  change Γ ⊢[PRAAx] le ((U+num 3*(j*H))*(F*H*U))
    ((U*quo F j+num 3*(F*H))*(j*H*U))
  exact le_of_eq_add (d := zero) (by ipra_lc 𝔞 U*𝔞 H*𝔞 U*natEq clear)

private def chargeBody : PTm 2 :=
  fstT (var 1) * inst2 (offB hB) (var 0) (fstT (sndT (var 1))) + sndT (sndT (var 1))

private def chargeData (U C M F : PTm n) : PTm n :=
  pairT U (pairT (pairT M F) C)

ipra_subst chargeData

private theorem charge_at (i U C M F : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeBody i (chargeData U C M F) ≐
      U*inst2 (offB hB) i (pairT M F)+C := by
  let data := chargeData U C M F
  have hs : Γ ⊢[PRAAx] sndT data ≐ pairT (pairT M F) C := snd_pair _ _
  have hm := (congrFst hs).eqTrans (fst_pair (pairT M F) C)
  have hc := (congrSnd hs).eqTrans (snd_pair (pairT M F) C)
  have hU : Γ ⊢[PRAAx] fstT data ≐ U := fst_pair _ _
  have read : inst2 chargeBody i data =
      fstT data*inst2 (offB hB) i (fstT (sndT data))+sndT (sndT data) := by
    simp only [chargeBody, inst2, PTm.subst_add, PTm.subst_mul, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Syn.subst_subst,
      subst_vecCons, subst_vecEmpty]
  rw [read]
  exact congrAdd (congrMul hU (congrInst2 (offB hB) (.eqRefl i) hm)) hc

private theorem charge_sum (r U C M F : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF chargeBody) r (chargeData U C M F) ≐
      U*ap2 (sumF (offB hB)) r (pairT M F)+r*C := by
  ipra_induct r using [subst_chargeData, subst_ap2, subst_pairT]
  · ipra_lc natEq (sum_zero (Γ := Γ) chargeBody (chargeData U C M F)) -
      𝔞 U*natEq (sum_zero (Γ := Γ) (offB hB) (pairT M F))
  · ipra_step [ih]
    let i : PTm (n+1) := var 0
    let u := Syn.shift U
    let c := Syn.shift C
    let m := Syn.shift M
    let f := Syn.shift F
    let data := chargeData u c m f
    let params := pairT m f
    let I : Fm PTm (n+1) := ap2 (sumF chargeBody) i data ≐
      u*ap2 (sumF (offB hB)) i params+i*c
    let Δ := I :: Γ.map Fm.shift
    change Δ ⊢[PRAAx] ap2 (sumF chargeBody) (succ i) data ≐
      u*ap2 (sumF (offB hB)) (succ i) params+succ i*c
    have previous : Δ ⊢[PRAAx] I := ih
    have grow := sum_succ' (Γ := Δ) chargeBody i data
    have tail := sum_succ' (Γ := Δ) (offB hB) i params
    have entry := charge_at (Γ := Δ) i u c m f
    ipra_lc natEq grow + natEq previous + natEq entry - Groth.ι (IPRA.Q.mk Δ u) * natEq tail

private theorem samples_on_interval (p M r z R B A h L : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A)
    (lower : Γ ⊢[PRAAx] le (block A h) M)
    (upper : Γ ⊢[PRAAx] le (M+r) L) :
    Γ ⊢[PRAAx] distanceBounded (value p (M+r) z R B A) (value p M z R B A)
      (unit p*ap2 (sumF (offB hB)) r (pairT M (fact L))+num 3*r*(fact L*unit h))
      (fact L*unit h*unit p) := by
  let F := fact L
  let H := unit h
  let U := unit p
  let C := num 3*(F*H)
  let D := F*H*U
  let x := parameters (shifted z B) (R+one) B A
  let y := pairT p (pairT M x)
  let t := body inverseF (rangeBody dirichletBody)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (factorial_positive L) (unit_positive h)) (unit_positive p)
  have rows : Γ ⊢[PRAAx] weightedRows t chargeBody r y (chargeData U C M F) qone one D := by
    unfold weightedRows
    ipra_enter [hi] with [hz, lower, upper] using
      [y, x, U, C, D, F, H, subst_parameters, subst_shifted, subst_block, fact, subst_ap2,
        GaussianEulerIntegralGammaIdentification.subst_source]
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (s r) :: Γ.map Fm.shift
    let j := succ (s M+i)
    let xx := parameters (shifted (s z) (s B)) (s R+one) (s B) (s A)
    have hit := le_trans lower (le_trans (le_add_right (s M) i) (le_succ_self (s M+i)))
    have last : _ ⊢[PRAAx] le j (s L) :=
      le_trans (le_congr (add_succ (s M) i) (.eqRefl _)
        (DiophantineNumberTheory.Hurwitz.add_le_add (le_refl (s M)) hi)) upper
    have budget := normalized_row (s p) (s z) (s R) (s B) (s A) (s h) j (s L) hz hit last
    have exactRow := (term_at (Γ := Δ) inverseF (rangeBody dirichletBody) i (s p) (pairT (s M) xx)).eqTrans
      (congrAp2 inverseF (.eqRefl _) ((range_row_at dirichletBody (s M) i xx).eqTrans
        (dirichlet_at (s M+i) (shifted (s z) (s B)) (s R+one) (s B) (s A))))
    have rowCanonical := GaussianRadiusExponentialName.sample_canonical (Γ := Δ)
      (GaussianNameRingLaws.negativeF GaussianEulerPositiveScalingConstant.exponentF)
      (GaussianEulerPositiveScalingConstant.radius (shifted (s z) (s B)) (s B) j one) (s p)
      (GaussianNameRingLaws.negativeData
        (GaussianEulerPositiveScalingConstant.exponentData (shifted (s z) (s B)) (s B) j one))
    have read := (GaussianRationalSyntheticDivision.qmul_congr exactRow (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ rowCanonical)
    have cost := (charge_at (Γ := Δ) i (unit (s p)) (num 3*(fact (s L)*unit (s h))) (s M) (fact (s L))).eqTrans
      (congrAdd (congrMul (.eqRefl _) (Harmonic.tail_at i (s M) (fact (s L)))) (.eqRefl _))
    exact bound_congr read.eqSymm (cost.eqSymm.eqTrans (one_mul _).eqSymm) (.eqRefl _) budget
  have summed := weighted_sum_bound t chargeBody r y (chargeData U C M F) qone one D hD rows
  have canon := sum_canonical (Γ := Γ) t r y
  have cost := (one_mul _).eqTrans (charge_sum (Γ := Γ) r U C M F)
  have split := finite_split (Γ := Γ) inverseF dirichletBody p M r x
  have read : Γ ⊢[PRAAx] qsub (value p (M+r) z R B A) (value p M z R B A) ≐ sum t r y :=
    (GaussianRationalSyntheticDivision.qsub_congr split (.eqRefl _)).eqTrans
      (GaussianRationalSyntheticDivision.qadd_sub_cancel (value p M z R B A) (sum t r y) canon)
  exact bound_congr ((GaussianReciprocalHorner.qmul_one_right _ canon).eqTrans read.eqSymm)
    (cost.eqTrans (by dsimp only [C, F, H, U]; ipra_ring)) (.eqRefl _) summed

/-- A prefix of one dyadic shell has norm at most `A/2^h` plus
the sample error `3*r/2^p` for its `r` included rows. -/
theorem shell_sample_budget (p r z R B A h : PTm n)
    (hz : Γ ⊢[PRAAx] Source z R B A)
    (upper : Γ ⊢[PRAAx] le (block A h+r) (block A (succ h))) :
    Γ ⊢[PRAAx] distanceBounded (value p (block A h+r) z R B A) (value p (block A h) z R B A)
      (A*unit p+num 3*r*unit h) (unit h*unit p) := by
  let J := block A h
  let L := block A (succ h)
  let F := fact L
  let H := unit h
  let U := unit p
  have full := HarmonicUpper.scaled_dyadic (Γ := Γ) J F A
  have edge := congrAp2 (sumF hB) (block_succ (Γ := Γ) A h).eqSymm (.eqRefl F)
  have harmonic := le_trans (HarmonicChebyshev.S_mono F upper) (le_congr edge (.eqRefl _) full)
  have split := sum_split (Γ := Γ) hB J r F
  have cap : Γ ⊢[PRAAx] le (ap2 (sumF (offB hB)) r (pairT J F)) (A*F) := by
    ipra_le sl harmonic with natEq split
  have hH := unit_positive (Γ := Γ) h
  have hU := unit_positive (Γ := Γ) p
  refine GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (positive_product _ _ (factorial_positive L) hH) hU)
    (positive_product _ _ hH hU) ?_
    (samples_on_interval p J r z R B A h L hz (le_refl J) upper)
  change Γ ⊢[PRAAx] le ((U*ap2 (sumF (offB hB)) r (pairT J F)+num 3*r*(F*H))*(H*U))
    ((A*U+num 3*r*H)*(F*H*U))
  ipra_le 𝔞 H*𝔞 U*𝔞 U*sl cap

#print axioms shell_sample_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocalSampleBudget
