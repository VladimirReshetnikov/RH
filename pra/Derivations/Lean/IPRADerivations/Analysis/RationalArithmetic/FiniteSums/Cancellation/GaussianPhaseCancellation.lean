import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReconstruction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianShiftCancellation

/-! Cancellation of a complete additive phase after averaging over
the nonzero scalars. The value at the unique zero of the phase is
(J - 1)V and all other values are -V. The factor V can depend on
the original index, and may vanish off the support. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale natScale_canonical subst_natScale)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalMonicReconstruction
  (spike subst_spike spikeSum spike_sum spike_body_at subst_spikeData active_on)
open GaussianRationalPermutationSum (contract subst_contract)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalFubini (column)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (J a V j : PTm n) := qsub (spike a (natScale J V) j) V

ipra_subst phase

def line (X p : PTm 2) (J i x a V : PTm n) :=
  lt a J ⋏ .all (lt (var 0) (Syn.shift J) ⟶
    inst2 X (inst2 p (Syn.shift i) (pairT (var 0) (Syn.shift x))) (Syn.shift x) ≐
      phase (Syn.shift J) (Syn.shift a) (Syn.shift V) (var 0))

ipra_subst line [Syn.subst_shift,Syn.shift_subst]

theorem line_sum (X p : PTm 2) (J i x a V : PTm n)
    (h : Γ ⊢[PRAAx] line X p J i x a V) :
    Γ ⊢[PRAAx] column (shifts X p) i J x ≐ qzero := by
  unfold line at h
  have e : Γ ⊢[PRAAx] column (shifts X p) i J x ≐
      qsub (spikeSum a (natScale J V) J) (sum constantBody J V) := by
    unfold spikeSum
    ipra_qsum_congr [hj] using [subst_spikeData,subst_natScale]
    exact (shift_at _ _ _ _ _).eqTrans ((h.andE₂.allOpen.wk.impE hj).eqTrans
      (qsub_congr (spike_body_at _ _ _).eqSymm (.eqRefl _)))
  have s := (spike_sum a _ J (natScale_canonical J V)).eqTrans (active_on _ _ _ h.andE₁)
  exact e.eqTrans ((qsub_congr s (constant_sum V J)).eqTrans (by ipra_gauss_eq))

theorem of_lines (X p q a V : PTm 2) (N J x : PTm n)
    (hj : Γ ⊢[PRAAx] le one J)
    (perms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      contract p q (Syn.shift N) (pairT (var 0) (Syn.shift x))))
    (lines : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      line X p (Syn.shift J) (var 0) (Syn.shift x)
        (inst2 a (var 0) (Syn.shift x)) (inst2 V (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] canceling X p q N J x := by
  refine .andI hj (.andI perms ?_)
  ipra_enter [hi] using [GaussianRationalFubini.subst_column]
  exact line_sum _ _ _ _ _ _ _ (lines.allOpen.wk.impE hi)

#print axioms of_lines

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
