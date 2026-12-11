import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalLattice
import IPRADerivations.Analysis.Integration.Partitions.GaussianPartitionedFiniteSumTotalDistance
import IPRADerivations.Analysis.Integration.Partitions.GaussianPartitionedFiniteSumWeightReplacement
import IPRADerivations.Core.EvalTactics

/-! The existing integer block comparison applied to the exact
reciprocal-image partition, with its actual nonuniform weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalComparison

open_ipra
open GaussianPartitionedFiniteSumDistance (blockLength coarseBody coarse_at blockAgreement)
open GaussianPartitionedFiniteSumTotalDistance (weighted_total_comparison unit_weight_bound)
open GaussianPartitionedFiniteSumWeightReplacement (original_rescale)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocalCells (imageWidth subst_imageWidth)
open GaussianRationalReciprocalLattice (cut data mesh sourceData timeIndex subst_sourceData subst_timeIndex subst_mesh subst_data
  lattice_positive lattice_cell_width lattice_cut_zero lattice_cuts_increasing)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedData (V A N y : PTm n) : PTm n := pairT (sourceData V A N) y

def weightedBody (g : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let v := fstT d
  let a := fstT (sndT d)
  let N := sndT (sndT d)
  qmul (inst2 g (var 0) (sndT (var 1)))
    (embed (imageWidth v (timeIndex a N (succ (var 0))) (timeIndex a N (var 0))))

ipra_subst weightedData [subst_sourceData]

def integral (g : PTm 2) (V A N y : PTm n) : PTm n := sum (weightedBody g) N (weightedData V A N y)

theorem weighted_at (g : PTm 2) (V A N y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody g) i (weightedData V A N y) ≐
      qmul (inst2 g i y) (embed (imageWidth V (timeIndex A N (succ i)) (timeIndex A N i))) := by
  let packet := weightedData V A N y
  let d := fstT packet
  have value : Γ ⊢[PRAAx] sndT packet ≐ y := snd_pair _ _
  have readV : Γ ⊢[PRAAx] fstT d ≐ V := by
    ipra_pair_simp using [d, packet, weightedData, sourceData]
  have readA : Γ ⊢[PRAAx] fstT (sndT d) ≐ A := by
    ipra_pair_simp using [d, packet, weightedData, sourceData]
  have readN : Γ ⊢[PRAAx] sndT (sndT d) ≐ N := by
    ipra_pair_simp using [d, packet, weightedData, sourceData]
  have readBody : Syn.subst ![i, weightedData V A N y] (Syn.subst ![var 0, sndT (var 1)] g) =
      inst2 g i (sndT (weightedData V A N y)) := by
    simp only [inst2, Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  simp only [weightedBody, inst2, subst_qmul, subst_embed, subst_imageWidth, subst_timeIndex,
    subst_fstT, subst_sndT, readBody, Syn.subst_var, ConciseIPRA.PTm.subst_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] qmul (inst2 g i (sndT packet))
    (embed (imageWidth (fstT d) (timeIndex (fstT (sndT d)) (sndT (sndT d)) (succ i))
      (timeIndex (fstT (sndT d)) (sndT (sndT d)) i))) ≐
    qmul (inst2 g i y) (embed (imageWidth V (timeIndex A N (succ i)) (timeIndex A N i)))
  ipra_congr (qmul (inst2 g (var 0) (var 1))
    (embed (imageWidth (var 2) (timeIndex (var 3) (var 4) (succ (var 0)))
      (timeIndex (var 3) (var 4) (var 0)))) : PTm 5)
    with [.eqRefl i, value, readV, readA, readN]

theorem integral_read (g : PTm 2) (V A N J y : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] qmul (fraction one (mesh V A N J)) (sum (coarseBody cut g) N (pairT (data V A N J) y)) ≐
      integral g V A N y := by
  let d := data V A N J
  let w := fraction one (mesh V A N J)
  let x := pairT d y
  let r := weightedData V A N y
  let f := coarseBody cut g
  refine (sum_multiply f w N x).eqSymm.eqTrans ?_
  change Γ ⊢[PRAAx] sum (multiplyBody f) N (pairT w x) ≐ sum (weightedBody g) N r
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] with [hA, hJ] using [r, w, x, d, subst_weightedData, subst_data, subst_mesh, subst_fraction]
  let sh (a : PTm n) := Syn.shift a
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let d' := data (sh V) (sh A) (sh N) (sh J)
  let M := mesh (sh V) (sh A) (sh N) (sh J)
  let row := inst2 g (var 0) (sh y)
  let length := blockLength cut (var 0) d'
  have first := (multiply_body_at (Γ := Δ) f (fraction one M) (var 0) (pairT d' (sh y))).eqTrans
    (qmul_congr (.eqRefl _) (coarse_at cut g (var 0) d' (sh y)))
  have factor := original_rescale M length row (lattice_positive (sh V) (sh A) (sh N) (sh J) hJ)
  have width := lattice_cell_width (sh V) (sh A) (sh N) (sh J) (var 0) hA hi hJ
  exact first.eqTrans (factor.eqTrans ((qmul_congr (.eqRefl row) width).eqTrans
    (weighted_at g (sh V) (sh A) (sh N) (sh y) (var 0)).eqSymm))

/-- Once the fine observations are locally close to each reversed
cell's tag, the exact nonuniform sum and the full ordinary fine sum
have a single error proportional to the total interval length. -/
theorem reciprocal_partition_comparison (f g : PTm 2) (V A N J x y E D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hJ : Γ ⊢[PRAAx] le one J) (hD : Γ ⊢[PRAAx] le one D)
    (localError : Γ ⊢[PRAAx] blockAgreement cut f g N (data V A N J) x y E D) :
    let M := mesh V A N J
    let length := ap2 cut N (data V A N J)
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction one M) (sum f length x)) (integral g V A N y)
      (length*E) (M*D) := by
  intro M length
  have hM := lattice_positive V A N J hJ
  have near := weighted_total_comparison cut f g N (data V A N J) x y E D
    (fraction one M) one M hD hM (lattice_cuts_increasing V A N J hA) (lattice_cut_zero V A N J)
    localError (unit_weight_bound M hM)
  exact distance_congr (.eqRefl _) (integral_read g V A N J y hA hJ) (one_mul _) (.eqRefl _) near

#print axioms integral_read
#print axioms reciprocal_partition_comparison

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalComparison
