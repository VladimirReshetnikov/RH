import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFold
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda

/-! The actual initial integer row of the original reweighted fold is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalFoldZero

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lam_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical positive_product qzero zero_represents)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qzero_canonical)
open PrimeRemainderGeometricHinge (arithmeticCoefficient hingeBody)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalFold (foldBody foldData fold_row_at largeBaseAt)
open PrimeRemainderRationalHinge (originalHinge reweight)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (s : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt s x) = scalarAt s (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem coefficient_zero (data : SmoothingData) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (arithmeticCoefficient data) zero x ≐ zero := by
  let M := scalarAt data.mesh x
  let F := fact (scalarAt data.horizon x)
  have L : Γ ⊢[PRAAx] Lam wt zero (pairT M F) ≐ zero := lam_zero wt _
  unfold arithmeticCoefficient inst2
  simp only [scalarAt,PTm.subst_mul,subst_ap2,subst_pairT,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  exact mul_eq_zero_of_left (mul_eq_zero_of_right L)

private theorem reweighted_zero (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x j : PTm n) :
    let g := reweight (originalHinge grid horizon data) horizon U V
    Γ ⊢[PRAAx] inst2 (hingeBody g) j (pairT zero x) ≐ zero := by
  intro g
  let y := pairT zero x
  have read : inst2 g.weight j y = inst2 (arithmeticCoefficient data) (fstT y) (sndT y)*
      (pw (scalarAt U (sndT y)) j*pw (scalarAt V (sndT y)) (monus (scalarAt horizon (sndT y)) j)) := by
    simp only [g,reweight,originalHinge,inst2,PTm.subst_mul,PTm.subst_monus,
      subst_scalarAt,subst_ap2,Syn.subst_subst,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,pw]
    have substitutions : (fun i : Fin 2 => Syn.subst ![j,y] (![fstT (var 1 : PTm 2),sndT (var 1)] i)) =
        ![fstT y,sndT y] := by
      funext i
      fin_cases i
      · change Syn.subst ![j,y] (fstT (var 1 : PTm 2)) = fstT y
        simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
      · change Syn.subst ![j,y] (sndT (var 1 : PTm 2)) = sndT y
        simp only [subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [substitutions]
  have coefficient : Γ ⊢[PRAAx] inst2 (arithmeticCoefficient data) (fstT y) (sndT y) ≐ zero :=
    (congrInst2 (arithmeticCoefficient data) (fst_pair zero x) (snd_pair zero x)).eqTrans (coefficient_zero data x)
  have weight : Γ ⊢[PRAAx] inst2 g.weight j y ≐ zero := read ▸ mul_eq_zero_of_left coefficient
  change Γ ⊢[PRAAx] inst2 (g.weight*pw (scalarAt g.largeBase (var 1)) (monus (scalarAt g.horizon (var 1)) (var 0))*
    monus (pw (scalarAt g.largeBase (var 1)) (var 0))
      (scalarAt g.primePower (var 1)*pw (scalarAt g.smallBase (var 1)) (var 0))) j y ≐ zero
  simp only [inst2,PTm.subst_mul]
  exact mul_eq_zero_of_left (mul_eq_zero_of_left weight)

/-- The zero-index row in the exact full normalized series contributes
zero before passing to the positive integer prefix. -/
theorem original_fold_initial_zero (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) :
    let g := reweight (originalHinge grid horizon data) horizon U V
    let N := scalarAt horizon x
    let u := scalarAt U x
    let v := scalarAt V x
    let D := pw (v*largeBaseAt grid x) N
    let mass := radiusPoint (monus v u) v
    Γ ⊢[PRAAx] inst2 (foldBody g) zero (foldData mass D N x) ≐ qzero := by
  intro g N u v D mass
  let y := pairT zero x
  have zeroSum : Γ ⊢[PRAAx] ap2 (sumF (hingeBody g)) N y ≐ zero := by
    refine sum_zero_of_bounded (hingeBody g) y N (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    simpa only [Δ,y,Syn.shift,subst_pairT,PTm.subst_zero] using
      reweighted_zero (Γ := Δ) grid horizon U V data (Syn.shift x) (var 0)
  have hA : Γ ⊢[PRAAx] le one (largeBaseAt grid x) := pw_one_le (Common.one_le_succ (scalarAt grid.denominator x)) _
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le (positive_product _ _ hV hA) N
  have radiusZero : Γ ⊢[PRAAx] radiusPoint zero D ≐ qzero :=
    canonical_unique _ _ _ D (ofGaussian_canonical _ _ hD) qzero_canonical hD
      (radius_represents zero D hD) (zero_represents D)
  exact (fold_row_at g mass D N zero x).eqTrans
    ((qmul_congr (.eqRefl mass) ((radius_congr zeroSum (.eqRefl D)).eqTrans radiusZero)).eqTrans (qmul_zero_right _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalFoldZero
