import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFlatMatrixSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalOuterProductSum

/-! Interchange of finite frequency energy and the corresponding sums
over coefficient pairs, all computed by the existing Gaussian folds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFrequencyEnergy

open_ipra
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalConjugationFiniteOperations (pointBody)
open GaussianRationalFiniteSum (sum sum_index_congr subst_sum)
open GaussianRationalFlatMatrixSum (flatBody flatSum flat_body_at flat_eq_row_first)
open GaussianRationalFubini (row rowFirst columnFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalOuterProductSum (entry conjugate_square)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row at frequency `k` uses data `((k,H),x)` in the original sum body. -/
def energyBody (f : PTm 2) : PTm 2 :=
  let y := sum f (fstT (var 1)) (pairT (pairT (var 0) (fstT (var 1))) (sndT (var 1)))
  qmul y (point y)

def energy (f : PTm 2) (N H x : PTm n) : PTm n := sum (energyBody f) N (pairT H x)

theorem energy_at (f : PTm 2) (H k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (energyBody f) k (pairT H x) ≐
      qmul (sum f H (pairT (pairT k H) x)) (point (sum f H (pairT (pairT k H) x))) := by
  simp only [energyBody, inst2, subst_qmul, subst_point, subst_sum, subst_pairT, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := sum_index_congr (Γ := Γ) f (fst_pair H x)
    (congrPairT (congrPairT (.eqRefl k) (fst_pair H x)) (snd_pair H x))
  exact qmul_congr h (point_congr h)

/-- Matrix rows are frequencies and columns are linear addresses of coefficient pairs. -/
def energyMatrix (f : PTm 2) : PTm 3 :=
  let h := fstT (var 2)
  let z := pairT (pairT (var 0) h) (sndT (var 2))
  inst3 (entry f (pointBody f)) (quo (var 1) h) (rem (var 1) h) (pairT z z)

theorem matrix_at (f : PTm 2) (H k t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (energyMatrix f) k t (pairT H x) ≐
      inst3 (entry f (pointBody f)) (quo t H) (rem t H)
        (pairT (pairT (pairT k H) x) (pairT (pairT k H) x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, t, pairT H x] (energyMatrix f) ≐ _
  simp only [energyMatrix, subst_inst3, subst_ap2, subst_pairT, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  apply congrInst3
  · exact congrAp2 quoF (.eqRefl t) (fst_pair H x)
  · exact congrAp2 remF (.eqRefl t) (fst_pair H x)
  · exact congrPairT (congrPairT (congrPairT (.eqRefl k) (fst_pair H x)) (snd_pair H x))
      (congrPairT (congrPairT (.eqRefl k) (fst_pair H x)) (snd_pair H x))

private theorem flat_energy_row (f : PTm 2) (H k x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (energyMatrix f) k (H*H) (pairT H x) ≐
      flatSum (entry f (pointBody f)) H H (pairT (pairT (pairT k H) x) (pairT (pairT k H) x)) := by
  ipra_qsum_congr [_live] using [GaussianRationalFubini.row, flatSum, shift_pairT]
  let sh (t : PTm n) := Syn.shift t
  let z := pairT (pairT (sh k) (sh H)) (sh x)
  exact (matrix_at f (sh H) (sh k) (var 0) (sh x)).eqTrans
    (flat_body_at (entry f (pointBody f)) (sh H) (var 0) (pairT z z)).eqSymm

/-- Each finite quadratic energy value is the sum over its mode pairs. -/
theorem energy_row (f : PTm 2) (H k x : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] inst2 (energyBody f) k (pairT H x) ≐ row (energyMatrix f) k (H*H) (pairT H x) := by
  let z := pairT (pairT k H) x
  have folded := (flat_energy_row f H k x).eqTrans
    ((flat_eq_row_first (entry f (pointBody f)) H H (pairT z z) hH).eqTrans (conjugate_square f H z))
  exact (energy_at f H k x).eqTrans folded.eqSymm

theorem energy_as_row_first (f : PTm 2) (N H x : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] energy f N H x ≐ rowFirst (energyMatrix f) N (H*H) (pairT H x) := by
  ipra_qsum_congr [_live] with [hH] using [energy, rowFirst, Syn.shift, subst_pairT, PTm.subst_mul]
  let sh (t : PTm n) := Syn.shift t
  let k : PTm (n+1) := var 0
  exact energy_row f (sh H) k (sh x) hH

/-- The exact finite energy as the sum over the same coefficient pairs,
with each pair summed over the original frequency interval. -/
theorem energy_by_pairs (f : PTm 2) (N H x : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] energy f N H x ≐ columnFirst (energyMatrix f) N (H*H) (pairT H x) :=
  (energy_as_row_first f N H x hH).eqTrans (GaussianRationalFubini.fubini _ _ _ _)

#print axioms energy_by_pairs

end LeanProofs.IPRA.Analysis.GaussianRationalFrequencyEnergy
