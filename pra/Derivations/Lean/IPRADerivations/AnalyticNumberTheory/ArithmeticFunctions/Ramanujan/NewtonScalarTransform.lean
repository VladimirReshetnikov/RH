import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingCoordinates
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonRingSequence

/-! # Scalar tests of the quadratic recurrence at an internal degree

Multiply the entire binomial transform by a single cyclic vector
before extracting its constant coefficient. No expansion at a
fixed natural numeral is involved. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis.RationalArithmetic (add)
open LeanProofs.IPRA.Analysis.RationalBinomial (transform)
open CyclicBinomial (coord subst_coord coord_congr args subst_args)
open CyclicRing (ofVector times subst_times factors factors_at convolution subst_convolution
  convolution_at of_entries coord_right coord_move)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem projected_row (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (convolution series series N m N N) =
      ofVector Γ N (rationalAdd N (projected N (succ m)) (projected N m)) := by
  refine of_entries ?_
  ipra_bind c hc with [hn] shifting [N,m] using [subst_convolution,subst_rationalAdd,subst_projected]
  exact ipra_chain [convolution_at series series m' N' N' hc, quadratic m' hn hc,
    ← rational_add_at _ _ _ _ hc]

def probeData (N m A : PTm n) := pairT (pairT N m) A
ipra_subst probeData [subst_pairT]

def probeRow : PTm 2 :=
  let d : PTm 2 := fstT (var 1)
  let N := fstT d
  coord N (sndT (var 1)) (times N (projected N (var 0)) (projected N (monus (sndT d) (var 0)))) zero

theorem probe_at (N m A i : PTm n) :
    Γ ⊢[PRAAx] inst2 probeRow i (probeData N m A) ≐
      coord N A (times N (projected N i) (projected N (monus m i))) zero := by
  ipra_eval! [probeRow,probeData,subst_coord,subst_times,subst_projected]

theorem probe_move (m A i : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] inst2 probeRow i (probeData N m A) ≐
      coord N (times N A (projected N (monus m i))) (projected N i) zero :=
  (probe_at N m A i).eqTrans (coord_move _ _ _ hn)

private theorem probe_factors (N m A i : PTm n) :
    Γ ⊢[PRAAx] inst2 probeRow i (probeData N m A) ≐
      coord N A (inst2 (factors series series) i (args N m N N)) zero := by
  refine ipra_chain [probe_at N m A i, coord_congr (.eqRefl _) ?_]
  refine Prf.eqTrans ?_ (factors_at series series N m N N i).eqSymm
  ipra_congr_app times [.eqRefl N,(series_at N i).eqSymm,(series_at N (monus m i)).eqSymm]
    using [subst_times]

theorem probe_total (m A : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] transform probeRow m (probeData N m A) ≐
      add (coord N A (projected N (succ m)) zero) (coord N A (projected N m) zero) := by
  have h1 := le_trans Common.one_le_two hn
  refine ipra_chain [
    ← binomial_product_at (factors series series) probeRow (cyclicTensor N) N A m (args N m N N)
      (probeData N m A) zero ?_,
    coord_right A (c := zero) h1 (projected_row m hn), rational_coordinate_add_right _ _ _ _ _ _]
  ipra_bind i _hi shifting [N,m,A] using [subst_probeData,subst_args,subst_cyclicTensor]
  exact probe_factors N' m' A' i

#print axioms projected_row
#print axioms probe_at
#print axioms probe_move
#print axioms probe_total

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
