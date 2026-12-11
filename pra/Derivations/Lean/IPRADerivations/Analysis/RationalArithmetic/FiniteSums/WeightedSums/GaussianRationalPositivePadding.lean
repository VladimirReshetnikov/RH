import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisMajorant
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! A common nonnegative radius adds one finite allowance per row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPositivePadding

open_ipra
open GaussianRationalAxisMajorant (pad pad_distance)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedRows (f : PTm 2) : PTm 2 :=
  pad (inst2 f (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def paddedData (x A D : PTm n) : PTm n := pairT x (pairT A D)
ipra_subst paddedData

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

theorem padded_at (f : PTm 2) (i x A D : PTm n) :
    Γ ⊢[PRAAx] inst2 (paddedRows f) i (paddedData x A D) ≐ pad (inst2 f i x) A D := by
  let args := paddedData x A D
  have right := snd_pair (Γ := Γ) x (pairT A D)
  have read := Prf.eqCongr (Γ := Γ) (Ax := PRAAx) (pad (inst2 f (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    (σ := ![i, fstT args, fstT (sndT args), sndT (sndT args)]) (σ' := ![i,x,A,D])
    (fun j => by
      fin_cases j
      · exact .eqRefl i
      · exact fst_pair x (pairT A D)
      · exact (congrFst right).eqTrans (fst_pair A D)
      · exact (congrSnd right).eqTrans (snd_pair A D))
  simpa [paddedRows, args, paddedData, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read

theorem padded_sum_distance (f : PTm 2) (N x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (sum (paddedRows f) N (paddedData x A D)) (sum f N x) (N*A) D := by
  ipra_qsum_dist A D [_hi] with [hD] using [subst_paddedData]
  exact distance_congr (padded_at f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift D)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (pad_distance _ _ _ hD)

theorem padded_bound_one (f : PTm 2) (N x A D C : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (pay : Γ ⊢[PRAAx] le (N*A) D) (base : Γ ⊢[PRAAx] bounded (sum f N x) C one) :
    Γ ⊢[PRAAx] bounded (sum (paddedRows f) N (paddedData x A D)) (C+one) one := by
  have large : Γ ⊢[PRAAx] bounded (sum f N x) (C*D) D :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hD
      (le_congr (.eqRefl _) (Common.mul_one_right (C*D)).eqSymm (le_refl _)) base
  have near := padded_sum_distance f N x A D hD
  refine bounded_radius_mono _ _ _ _ _ hD (le_refl one) ?_ (norm_from_distance_same hD near large)
  exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (C*D) pay)

#print axioms padded_bound_one

end LeanProofs.IPRA.Analysis.GaussianRationalPositivePadding
