import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCells
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.ImageGrids.Lattice.GaussianEulerPositivePowerChartImageWeights
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.DyadicNames

/-! Read the nonuniform reciprocal cells as exact integer blocks on a
single common refinement using the existing image-lattice program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalLattice

open_ipra
open LeanProofs.IPRA.Foundations.DyadicNames (monus_anti)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEulerPositivePowerChartImageLattice (absolute cutData cutF meshDenominator ordered node_fraction
  absolute_below absolute_as_relative cut_increasing cut_zero mesh_positive start)
open GaussianEulerPositivePowerChartImageWeights (fraction_difference)
open GaussianPartitionedFiniteSum (increasing cut_step)
open GaussianPartitionedFiniteSumDistance (blockLength)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocalCells (imageWidth image_width_read)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open RationalGaussianEmbedding (embed embed_add embed_negative)
open RationalGaussianRealPart (embed_congr)
open RationalProductWitness (denominatorGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceData (V A N : PTm n) : PTm n := pairT V (pairT A N)
def timeIndex (A N i : PTm n) : PTm n := A+monus N i
def numeratorBody : PTm 2 := fstT (var 1)
def denominatorBody : PTm 2 := timeIndex (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst sourceData
ipra_subst timeIndex

def mesh (V A N J : PTm n) : PTm n := meshDenominator denominatorBody N (sourceData V A N) J
def data (V A N J : PTm n) : PTm n := cutData N (sourceData V A N) J
def cut : PR 2 := cutF numeratorBody denominatorBody

ipra_subst mesh [GaussianEulerPositivePowerChartImageLattice.subst_meshDenominator]
ipra_subst data [GaussianEulerPositivePowerChartImageLattice.subst_cutData]

private theorem numerator_at (V A N i : PTm n) : Γ ⊢[PRAAx]
    inst2 numeratorBody i (sourceData V A N) ≐ V := by
  simpa only [numeratorBody, inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, sourceData]
    using fst_pair (Γ := Γ) V (pairT A N)

private theorem denominator_at (V A N i : PTm n) : Γ ⊢[PRAAx]
    inst2 denominatorBody i (sourceData V A N) ≐ timeIndex A N i := by
  simp only [denominatorBody, inst2, sourceData, subst_timeIndex, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp

private theorem positive_data (V A N : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] denominatorGuard denominatorBody (succ N) (sourceData V A N) := by
  unfold denominatorGuard
  ipra_enter [_hi] with [hA] using [subst_sourceData]
  let sh (a : PTm n) := Syn.shift a
  exact le_congr (.eqRefl _) (denominator_at (sh V) (sh A) (sh N) (var 0)).eqSymm
    (le_trans hA (le_add_right (sh A) (monus (sh N) (var 0))))

private theorem ordered_data (V A N : PTm n) :
    Γ ⊢[PRAAx] ordered numeratorBody denominatorBody N (sourceData V A N) := by
  unfold ordered
  ipra_enter [inside] using [subst_sourceData]
  let sh (a : PTm n) := Syn.shift (Syn.shift a)
  have underlying := mul_le_mul_left (sh V) (add_le_add_left (sh A) (monus_anti (N := sh N) inside.andE₁))
  exact le_congr (congrMul (numerator_at (sh V) (sh A) (sh N) (var 1)).eqSymm
      (denominator_at (sh V) (sh A) (sh N) (var 0)).eqSymm)
    (congrMul (numerator_at (sh V) (sh A) (sh N) (var 0)).eqSymm
      (denominator_at (sh V) (sh A) (sh N) (var 1)).eqSymm) underlying

theorem lattice_positive (V A N J : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] le one (mesh V A N J) :=
  mesh_positive denominatorBody N (sourceData V A N) J hJ

theorem lattice_cuts_increasing (V A N J : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] increasing cut (data V A N J) :=
  cut_increasing numeratorBody denominatorBody N (sourceData V A N) J (positive_data V A N hA) (ordered_data V A N)

theorem lattice_cut_zero (V A N J : PTm n) : Γ ⊢[PRAAx] ap2 cut zero (data V A N J) ≐ zero :=
  cut_zero numeratorBody denominatorBody N (sourceData V A N) J

def firstAddress (V A N J : PTm n) : PTm n := start numeratorBody denominatorBody N (sourceData V A N) J

theorem lattice_node (V A N J i : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hi : Γ ⊢[PRAAx] le i N) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] fraction (firstAddress V A N J+ap2 cut i (data V A N J)) (mesh V A N J) ≐
      fraction V (timeIndex A N i) := by
  let x := sourceData V A N
  let M := mesh V A N J
  have hs := positive_data V A N hA
  have read := (absolute_as_relative numeratorBody denominatorBody i N x J hs (ordered_data V A N) hi).eqTrans
    (absolute_below numeratorBody denominatorBody i N x J hi)
  exact (GaussianCompactRiemannName.fraction_congr _ _ M M read (.eqRefl _)).eqTrans
    ((node_fraction numeratorBody denominatorBody i N x J hs hi hJ).eqTrans
      (GaussianCompactRiemannName.fraction_congr _ _ _ _ (numerator_at V A N i) (denominator_at V A N i)))

/-- The generic partitioned finite-sum block length is the exact
reciprocal cell width, even on a finer supplied base mesh. -/
theorem lattice_cell_width (V A N J i : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hi : Γ ⊢[PRAAx] lt i N) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] fraction (blockLength cut i (data V A N J)) (mesh V A N J) ≐
      embed (imageWidth V (timeIndex A N (succ i)) (timeIndex A N i)) := by
  let M := mesh V A N J
  let B := firstAddress V A N J
  let u := ap2 cut i (data V A N J)
  let v := ap2 cut (succ i) (data V A N J)
  let a := timeIndex A N (succ i)
  let b := timeIndex A N i
  have hM := lattice_positive V A N J hJ
  have order := cut_step cut (data V A N J) i (lattice_cuts_increasing V A N J hA)
  have diff := fraction_difference (B+u) (B+v) M hM (add_le_add_left B order)
  have width : Γ ⊢[PRAAx] monus (B+v) (B+u) ≐ blockLength cut i (data V A N J) :=
    (congrMonus (add_comm B v) (add_comm B u)).eqTrans (monus_add_add v u B)
  have ha : Γ ⊢[PRAAx] le one a := le_trans hA (le_add_right A _)
  have hab : Γ ⊢[PRAAx] le a b := add_le_add_left A (monus_anti (le_succ_self i))
  have hb := le_trans ha hab
  have low := lattice_node V A N J i hA (le_of_lt hi) hJ
  have high := lattice_node V A N J (succ i) hA hi hJ
  have realRead : Γ ⊢[PRAAx] qsub (fraction V a) (fraction V b) ≐ embed (imageWidth V a b) :=
    (qsub_congr (fraction_embedding V a ha).eqSymm (fraction_embedding V b hb).eqSymm).eqTrans
      ((qadd_congr (.eqRefl _) (embed_negative _).eqSymm).eqTrans
        ((embed_add _ _).eqSymm.eqTrans (embed_congr (image_width_read V a b ha hab))))
  exact (GaussianCompactRiemannName.fraction_congr _ _ _ _ width.eqSymm (.eqRefl _)).eqTrans
    (diff.eqSymm.eqTrans ((qsub_congr high low).eqTrans realRead))

#print axioms lattice_cuts_increasing
#print axioms lattice_node
#print axioms lattice_cell_width

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalLattice
