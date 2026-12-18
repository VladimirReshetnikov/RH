import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric

/-! # Intertwining on a filtered set of matrix ranks

On retained ranks only, the model acts by isometries, intertwines
the original rectangular matrix and translates on a specified fiber.
The zero tag gives translation on the whole group and works for both
coordinate subgroups at once. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open RationalIndependentColumns (isometries isometry_at subst_isometries)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool} {U B K tag : PTm 2}
variable {q p d f H G A m s i x y a b N u : PTm n}

def actionRow (tag U B : PTm 2) (H A m s N i x y u : PTm n) :=
  let V := inst2 B i y
  isMetricIsometry H V s ⋏
  matEq (matMul (inst2 U i x) A m m s) (matMul A V m s s) m s ⋏
  fiberCovariance B B tag V s N i y y u u zero

ipra_subst actionRow [subst_isMetricIsometry,subst_matEq,subst_matMul,subst_fiberCovariance,subst_inst2]

def filteredAction (tag U B K : PTm 2) (q p d f H A m s x y a b : PTm n) :=
  let N := total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let v := args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift a) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift b) ≐ zero) ⟶
    actionRow tag U B (Syn.shift H) (Syn.shift A) (Syn.shift m) (Syn.shift s) N (var 0)
      (Syn.shift x) (Syn.shift y) v)

ipra_subst filteredAction [Syn.shift_subst,Syn.subst_shift,subst_total,subst_args,subst_factorRank,
  subst_inst2,subst_actionRow]

theorem filteredAction_at (h : Γ ⊢[PRAAx] filteredAction tag U B K q p d f H A m s x y a b)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (ka : Γ ⊢[PRAAx] neg (inst2 K (leftRank q p d f i) a ≐ zero))
    (kb : Γ ⊢[PRAAx] neg (inst2 K (rightRank q p d f i) b ≐ zero)) :
    Γ ⊢[PRAAx] actionRow tag U B H A m s (total q p d f) i x y (args q p d f) := by
  ipra_elim h at i with [hi,ka,kb] using [filteredAction,subst_total,subst_args,subst_inst2,
    subst_factorRank,subst_actionRow,factorRank]

theorem restrict_fiber (tag : PTm 2)
    (h : Γ ⊢[PRAAx] filteredAction zero U B K q p d f H A m s x y a b) :
    Γ ⊢[PRAAx] filteredAction tag U B K q p d f H A m s x y a b := by
  unfold filteredAction
  ipra_enter [hi,ka,kb] with [h] using [subst_filteredAction,subst_total,subst_args,subst_inst2,
    subst_factorRank,subst_actionRow]
  have law := filteredAction_at h hi ka kb
  have all := law.andE₂.andE₂
  refine .andI law.andE₁ (.andI law.andE₂.andE₁ ?_)
  unfold fiberCovariance
  ipra_enter [hj,_hit] with [all] using [subst_fiberCovariance,subst_inst2,subst_matEq,
    subst_matMul,subst_args,subst_total]
  exact fiberCovariance_at all hj (by simp only [inst2,ConciseIPRA.PTm.subst_zero]; exact .eqRefl _)

theorem filtered_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (kb : Γ ⊢[PRAAx] neg (inst2 K zero b ≐ zero))
    (gn : Γ ⊢[PRAAx] nonzero (determinant G m)) (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (h : Γ ⊢[PRAAx] filteredAction (factor side) U B K q p d f H A m s x y a b) :
    Γ ⊢[PRAAx] filteredRows side U B K q p d f G H A m s x y a b := by
  unfold filteredRows sampleRows
  ipra_enter [hg] with [hq,hp,kb,gn,hn,iso,h] using [subst_filteredAction,subst_total,subst_args,
    subst_inst2,subst_sampleRow,subst_isometries,subst_nonzero,subst_determinant,subst_factorModulus,
    Samples.subst_length,Samples.subst_data]
  ipra_scope g sh Δ shifting [d,f]
  have pos := Samples.size_pos d' f' hp kb
  have row := Samples.locate_spec hq hp pos hg
  have law := filteredAction_at h row.andE₁ row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂
  exact sampleRow_of_intertwining side gn hn (Samples.retained side hq hp pos hg)
    (isometry_at iso row.andE₁) law.andE₁ law.andE₂.andE₁ law.andE₂.andE₂

theorem both_filtered_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (kb : Γ ⊢[PRAAx] neg (inst2 K zero b ≐ zero))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (h : Γ ⊢[PRAAx] filteredAction zero U B K q p d f H A m s x y a b) :
    Γ ⊢[PRAAx] filteredRows false U B K q p d f G H A m s x y a b ⋏
      filteredRows true U B K q p d f G H A m s x y a b := by
  have gn := symmetric_positive_nonzero _ _ gs gp
  have hn := symmetric_positive_nonzero _ _ hs hpiv
  exact .andI (filtered_rows hq hp kb gn hn iso (restrict_fiber _ h))
    (filtered_rows hq hp kb gn hn iso (restrict_fiber _ h))

#print axioms filtered_rows
#print axioms both_filtered_rows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
