import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussFrequency

/-! Exact finite interchange between the residue-class phase sums and
the weighted Fourier coefficients of the original native twist. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFiniteFourierFubini

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row rowFirst column columnFirst fubini)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussFrequency (frequencyBody frequencySum frequency_at)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def phaseData (H l a x : PTm n) : PTm n := pairT (pairT H l) (pairT a x)
ipra_subst phaseData

/-- The index program can supply either sign of the frequency, reduced
as needed modulo the original conductor. -/
def phaseBody (index weights : PTm 2) : PTm 2 :=
  let t := var 1
  let H := fstT (fstT t)
  let l := sndT (fstT t)
  let a := fstT (sndT t)
  let x := sndT (sndT t)
  qmul (rootSample l H (rem (inst2 index (var 0) x*a) H)) (inst2 weights (var 0) x)

def phaseSum (index weights : PTm 2) (H l a N x : PTm n) : PTm n :=
  sum (phaseBody index weights) N (phaseData H l a x)

theorem phase_at (index weights : PTm 2) (H l a k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (phaseBody index weights) k (phaseData H l a x) ≐
      qmul (rootSample l H (rem (inst2 index k x*a) H)) (inst2 weights k x) := by
  let z := phaseData H l a x
  have h : Γ ⊢[PRAAx] fstT (fstT z) ≐ H := by ipra_pair_simp using [z, phaseData]
  have p : Γ ⊢[PRAAx] sndT (fstT z) ≐ l := by ipra_pair_simp using [z, phaseData]
  have r : Γ ⊢[PRAAx] fstT (sndT z) ≐ a := by ipra_pair_simp using [z, phaseData]
  have v : Γ ⊢[PRAAx] sndT (sndT z) ≐ x := by ipra_pair_simp using [z, phaseData]
  change Γ ⊢[PRAAx] Syn.subst ![k, z] (phaseBody index weights) ≐ _
  simp only [phaseBody, subst_inst2, subst_qmul, subst_rootSample, subst_ap2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_mul]
  refine qmul_congr ?_ (congrInst2 weights (.eqRefl k) v)
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [p, h, congrAp2 remF (congrMul (congrInst2 index (.eqRefl k) v) r) h]

def data (q o d c l x : PTm n) : PTm n :=
  pairT (pairT (pairT q o) (pairT d c)) (pairT l x)
ipra_subst data

private def qAt (t : PTm n) := fstT (fstT (fstT t))
private def oAt (t : PTm n) := sndT (fstT (fstT t))
private def dAt (t : PTm n) := fstT (sndT (fstT t))
private def cAt (t : PTm n) := sndT (sndT (fstT t))
private def lAt (t : PTm n) := fstT (sndT t)
private def xAt (t : PTm n) := sndT (sndT t)

private theorem data_at (q o d c l x : PTm n) :
    let t := data q o d c l x
    Γ ⊢[PRAAx] (qAt t ≐ q) ⋏ (oAt t ≐ o) ⋏ (dAt t ≐ d) ⋏ (cAt t ≐ c) ⋏ (lAt t ≐ l) ⋏ (xAt t ≐ x) := by
  intro t
  unfold qAt oAt dAt cAt lAt xAt
  ipra_split!
  all_goals ipra_pair_simp using [t, data]

def matrix (index weights : PTm 2) : PTm 3 :=
  let t := var 2
  qmul (nativeTwist (qAt t) (oAt t) (dAt t) (cAt t) (var 0))
    (inst2 (phaseBody index weights) (var 1) (phaseData (qAt t*dAt t) (lAt t) (var 0) (xAt t)))

private theorem matrix_at (index weights : PTm 2) (q o d c l a k x : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix index weights) a k (data q o d c l x) ≐
      qmul (nativeTwist q o d c a) (inst2 (phaseBody index weights) k (phaseData (q*d) l a x)) := by
  let t := data q o d c l x
  ipra_rcases data_at (Γ := Γ) q o d c l x as ⟨hq, ho, hd, hc, hl, hx⟩
  change Γ ⊢[PRAAx] inst3 (matrix index weights) a k t ≐ _
  change Γ ⊢[PRAAx] Syn.subst ![a, k, t] (matrix index weights) ≐ _
  simp only [matrix, subst_inst2, subst_qmul, subst_nativeTwist, subst_phaseData, qAt, oAt, dAt, cAt,
    lAt, xAt, subst_fstT, subst_sndT, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply qmul_congr
  · ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hq, ho, hd, hc, .eqRefl a] using [qAt, oAt, dAt, cAt, subst_nativeTwist]
  · exact congrInst2 _ (.eqRefl k) (congrPairT (congrPairT (congrMul hq hd) hl) (congrPairT (.eqRefl a) hx))

/-- The residue row is the actual Fourier-weighted phase sum in that
class multiplied by the original retained coefficient. -/
theorem row_at (index weights : PTm 2) (q o d c l a N x : PTm n) :
    Γ ⊢[PRAAx] row (matrix index weights) a N (data q o d c l x) ≐
      qmul (nativeTwist q o d c a) (phaseSum index weights (q*d) l a N x) := by
  let w := nativeTwist q o d c a
  let z := phaseData (q*d) l a x
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody (phaseBody index weights)) N (pairT w z)).eqTrans
    (sum_multiply _ _ _ _)
  ipra_qsum_congr [_live] using
    [row, subst_data, w, z, subst_nativeTwist, subst_phaseData, subst_pairT, PTm.subst_mul]
  let sh (r : PTm n) := Syn.shift r
  exact matrix_at index weights (sh q) (sh o) (sh d) (sh c) (sh l) (sh a) (var 0) (sh x)

def weightedBody (index weights : PTm 2) : PTm 2 :=
  let t := var 1
  let x := xAt t
  qmul (inst2 weights (var 0) x)
    (frequencySum (qAt t) (oAt t) (dAt t) (cAt t) (lAt t) (inst2 index (var 0) x))

private theorem subst_frequency_sum {m : ℕ} (σ : Fin n → PTm m) (q o d c l k : PTm n) :
    Syn.subst σ (frequencySum q o d c l k) =
      frequencySum (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ d) (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ k) := by
  simp only [frequencySum, TwistThetaGaussPermutation.data, subst_sum, subst_pairT, PTm.subst_mul]

theorem weighted_at (index weights : PTm 2) (q o d c l k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody index weights) k (data q o d c l x) ≐
      qmul (inst2 weights k x) (frequencySum q o d c l (inst2 index k x)) := by
  let t := data q o d c l x
  ipra_rcases data_at (Γ := Γ) q o d c l x as ⟨hq, ho, hd, hc, hl, hx⟩
  change Γ ⊢[PRAAx] Syn.subst ![k, t] (weightedBody index weights) ≐ _
  simp only [weightedBody, subst_inst2, subst_qmul, subst_frequency_sum, qAt, oAt, dAt, cAt,
    lAt, xAt, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr (congrInst2 weights (.eqRefl k) hx) ?_
  ipra_congr (frequencySum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hq, ho, hd, hc, hl, congrInst2 index (.eqRefl k) hx] using [qAt, oAt, dAt, cAt, lAt, xAt, subst_frequency_sum]

private theorem frequency_entry (index weights : PTm 2) (q o d c l a k x : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix index weights) a k (data q o d c l x) ≐
      qmul (inst2 weights k x)
        (inst2 frequencyBody a (TwistThetaGaussPermutation.data q o d c l (inst2 index k x))) := by
  let W := inst2 weights k x
  let C := nativeTwist q o d c a
  let v := inst2 index k x
  have entry := matrix_at (Γ := Γ) index weights q o d c l a k x
  have phase := phase_at (Γ := Γ) index weights (q*d) l a k x
  exact entry.eqTrans ((qmul_congr (.eqRefl C) phase).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_commutative _ W).eqTrans
      (qmul_congr (.eqRefl W) (frequency_at q o d c l v a).eqSymm))))

private theorem frequency_column (index weights : PTm 2) (q o d c l k x : PTm n) :
    Γ ⊢[PRAAx] column (matrix index weights) k (q*d) (data q o d c l x) ≐
      inst2 (weightedBody index weights) k (data q o d c l x) := by
  let W := inst2 weights k x
  let v := inst2 index k x
  let a := TwistThetaGaussPermutation.data q o d c l v
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody frequencyBody) (q*d) (pairT W a)).eqTrans
    ((sum_multiply _ _ _ _).eqTrans (weighted_at index weights q o d c l k x).eqSymm)
  ipra_qsum_congr [_live] using [column, W, a, v, subst_inst2, TwistThetaGaussPermutation.data,
    subst_data, subst_pairT, PTm.subst_mul]
  let sh (r : PTm n) := Syn.shift r
  simpa only [sh, Syn.shift, subst_inst2, TwistThetaGaussPermutation.data, subst_pairT, PTm.subst_mul] using
    frequency_entry index weights (sh q) (sh o) (sh d) (sh c) (sh l) (var 0) (sh k) (sh x)

/-- Interchanging the actual class rows and the actual frequency
columns keeps the identical original native coefficients and weights. -/
theorem weighted_fourier_fubini (index weights : PTm 2) (q o d c l N x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (matrix index weights) (q*d) N (data q o d c l x) ≐
      sum (weightedBody index weights) N (data q o d c l x) := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  ipra_qsum_congr [_live] using [columnFirst, subst_data, subst_pairT, PTm.subst_mul]
  let sh (r : PTm n) := Syn.shift r
  exact frequency_column index weights (sh q) (sh o) (sh d) (sh c) (sh l) (var 0) (sh x)

#print axioms row_at
#print axioms weighted_fourier_fubini

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFiniteFourierFubini
