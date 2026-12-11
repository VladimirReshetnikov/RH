import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecaySharedDenominator
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentCommonGrid

/-! Finite periodization of the actual even Gaussian observations. The
pairs read both halves of the grid and include points at the seam. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPeriodization

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation observation_numerator_congr)
open GaussianEulerDecaySharedDenominator (shared_denominator_global_increment)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalHorner (positive_product qadd subst_qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- A rational spatial increment on a bounded interval changes the
original Gaussian weight by a term linear in the increment and the
shared observation error. -/
theorem gaussian_increment (p a h P c d T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (top : Γ ⊢[PRAAx] le (a+h) (T*P)) : Γ ⊢[PRAAx] distanceBounded
      (weight p (a+h) P c d) (weight p a P c d)
        (num 16*c*T*h*unit p+num 14*d*P) (d*P*unit p) := by
  let B := d*(P*P)
  let H := c*h*(two*a+h)
  have hB := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have hU := unit_positive (Γ := Γ) p
  have range : Γ ⊢[PRAAx] le (two*a+h) (two*T*P) := by ipra_le 2*sl top+𝔞 h
  have read := observation_numerator_congr (Γ := Γ) (c*(a*a)+H) (c*((a+h)*(a+h))) B p (by dsimp only [H]; ipra_ring)
  have raw := distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (shared_denominator_global_increment p (c*(a*a)) H B hB)
  apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hB hU)
    (positive_product _ _ (positive_product _ _ hd hP) hU) ?_ raw
  unfold H B
  ipra_le (8*𝔞 c*𝔞 h*𝔞 d*𝔞 P*𝔞(unit p)*𝔞(unit p))*sl range

/-- The two absolute arguments represent `k+r/P` and `-k-1+r/P`. -/
def paired (p c d P k r : PTm n) : PTm n :=
  qadd (weight p (k*P+r) P c d) (weight p (monus (succ k*P) r) P c d)
ipra_subst paired [PTm.subst_succ, PTm.subst_monus]

private def parameters (p c d P : PTm n) : PTm n := pairT (pairT p P) (pairT c d)
ipra_subst parameters

def rowData (p c d P r : PTm n) : PTm n := pairT r (parameters p c d P)
ipra_subst rowData

def pairedBody : PTm 2 :=
  let t := sndT (var 1)
  paired (fstT (fstT t)) (fstT (sndT t)) (sndT (sndT t)) (sndT (fstT t)) (var 0) (fstT (var 1))

theorem paired_at (p c d P k r : PTm n) : Γ ⊢[PRAAx]
    inst2 pairedBody k (rowData p c d P r) ≐ paired p c d P k r := by
  let t := rowData p c d P r
  change Γ ⊢[PRAAx] inst2 pairedBody k t ≐ _
  simp only [pairedBody, inst2, subst_paired, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : Γ ⊢[PRAAx] fstT (fstT (sndT t)) ≐ p := by ipra_pair_simp using [t, rowData, parameters]
  have hd : Γ ⊢[PRAAx] sndT (sndT (sndT t)) ≐ d := by ipra_pair_simp using [t, rowData, parameters]
  have hc : Γ ⊢[PRAAx] fstT (sndT (sndT t)) ≐ c := by ipra_pair_simp using [t, rowData, parameters]
  have hP : Γ ⊢[PRAAx] sndT (fstT (sndT t)) ≐ P := by ipra_pair_simp using [t, rowData, parameters]
  have hr : Γ ⊢[PRAAx] fstT t ≐ r := by ipra_pair_simp using [t, rowData]
  ipra_congr (paired (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp, hc, hd, hP, .eqRefl k, hr] using [subst_paired]

def period (p c d P K r : PTm n) : PTm n := sum pairedBody K (rowData p c d P r)
ipra_subst period

def data (p c d P K : PTm n) : PTm n := pairT K (parameters p c d P)
ipra_subst data

def periodBody : PTm 2 := sum pairedBody (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem period_at (p c d P K r : PTm n) : Γ ⊢[PRAAx]
    inst2 periodBody r (data p c d P K) ≐ period p c d P K r := by
  simp only [periodBody, inst2, subst_sum, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact sum_index_congr pairedBody (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

#print axioms gaussian_increment
#print axioms period_at

end LeanProofs.IPRA.Analysis.GaussianFourierPeriodization
