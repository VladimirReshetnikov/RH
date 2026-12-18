import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAmplitudeIntertwining

/-! # Sampled translates from compressed amplitudes

Both coordinate subgroups use the same two compressed identities.
The model need only translate on the specified fiber. Setting the
tag to zero gives both coordinate tests at once. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open RationalIndependentColumns (isometries isometry_at subst_isometries)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry amplitudeLaw
  subst_amplitudeLaw intertwining_of_amplitudes)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U B K tag : PTm 2}
variable {q p d f H G A m s i x y a b : PTm n}

def amplitudeRow (tag U B : PTm 2) (G H A m s N i x y u : PTm n) :=
  let V := inst2 B i y
  isMetricIsometry H V s ⋏ amplitudeLaw G H (inst2 U i x) V A m s ⋏
    fiberCovariance B B tag V s N i y y u u zero

ipra_subst amplitudeRow [subst_isMetricIsometry,subst_amplitudeLaw,subst_fiberCovariance,subst_inst2]

def filteredAmplitudes (tag U B K : PTm 2) (q p d f G H A m s x y a b : PTm n) :=
  let N := total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let v := args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift a) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift b) ≐ zero) ⟶
    amplitudeRow tag U B (Syn.shift G) (Syn.shift H) (Syn.shift A) (Syn.shift m) (Syn.shift s)
      N (var 0) (Syn.shift x) (Syn.shift y) v)

ipra_subst filteredAmplitudes [Syn.shift_subst,Syn.subst_shift,subst_total,subst_args,subst_factorRank,
  subst_inst2,subst_amplitudeRow]

theorem filtered_action_of_amplitudes
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (h : Γ ⊢[PRAAx] filteredAmplitudes tag U B K q p d f G H A m s x y a b) :
    Γ ⊢[PRAAx] filteredAction tag U B K q p d f H A m s x y a b := by
  unfold filteredAction
  ipra_enter [hi,ka,kb] with [gs,gp,hs,hp,iso] using [subst_total,subst_args,subst_factorRank,
    subst_inst2,subst_isometries,subst_actionRow,subst_symmetric,subst_positivePivots]
  have row := ((h.allOpen.wk3.impE hi).impE ka).impE kb
  have inter := intertwining_of_amplitudes gs gp hs (symmetric_positive_nonzero _ _ hs hp)
    (isometry_at iso hi) row.andE₁ row.andE₂.andE₁
  exact .andI row.andE₁ (.andI inter row.andE₂.andE₂)

theorem rows_of_amplitudes (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (kb : Γ ⊢[PRAAx] neg (inst2 K zero b ≐ zero))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (h : Γ ⊢[PRAAx] filteredAmplitudes zero U B K q p d f G H A m s x y a b) :
    Γ ⊢[PRAAx] filteredRows false U B K q p d f G H A m s x y a b ⋏
      filteredRows true U B K q p d f G H A m s x y a b :=
  both_filtered_rows hq hp kb gs gp hs hpiv iso (filtered_action_of_amplitudes gs gp hs hpiv iso h)

#print axioms filtered_action_of_amplitudes
#print axioms rows_of_amplitudes

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
