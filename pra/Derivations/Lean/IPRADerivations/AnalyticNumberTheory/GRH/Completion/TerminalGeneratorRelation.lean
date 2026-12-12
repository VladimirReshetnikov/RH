import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalFiberRightInverse

/-! The same pure power traces used to recover the modulus already
control its value at every labelled generator image. Use the target
vector −aᵢᵐ in the transpose Vandermonde estimate. Its mixed moments
are just the negatives of the second half of the pure traces. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorRelation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalMatrixFiniteSums (sum_negative negative_body_at)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalPowerAlgebra (power_add)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (power bound_congr bounded_negative)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalRowIndependence (transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed_negative)
open TerminalGeneratorCoefficients (expected fits)
open TerminalGeneratorHankel (images close power_at)
open TerminalGeneratorRank (certified)
open TerminalGeneratorReadback (value readback)
open TerminalGeneratorResidual (at_image loss)
open TerminalGeneratorSide (generator)
open TerminalTraceGenerator (pure powers relation regular)
open TerminalTraceRecovery (at_modulus)
open TerminalTraceSamples (total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := qnegative (power (entry (fstT (var 1)) (var 0)) (sndT (var 1)))
def negatives (A m : PTm n) := sequence body m (pairT A m)
def cost (m H Q : PTm n) := loss m H Q (pw H m)

ipra_subst negatives
ipra_subst cost

theorem at_negative (A m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (negatives A m) j ≐ qnegative (power (entry A j) m) := by
  refine (sequence_decode body (x := pairT A m) hj).eqTrans ?_
  ipra_eval [body]

theorem height (A m H : PTm n) (h : Γ ⊢[PRAAx] images A m H) :
    Γ ⊢[PRAAx] images (negatives A m) m (pw H m) := by
  unfold images
  ipra_enter [hj] with [h]
  ipra_scope j sh Δ shifting [A,m]
  ipra_specialize h at j as b with [hj] using [images]
  exact bound_congr (at_negative A' m' j hj).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative _ _ _ (le_refl one) (bounded_power_integer _ _ _ b))

theorem moment (A m i : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
      expected A (negatives A m) m i ≐ qnegative (total (pure A m) m (i+m)) := by
  refine Prf.eqTrans ?_ (sum_negative TerminalTraceSamples.body _ _)
  unfold expected rowDot
  ipra_qsum_congr [hj] with [ha,hi]
  ipra_scope j sh Δ shifting [A,m,i]
  have x := (transpose_lookup (W A' m') m' m' i' j hi hj).eqTrans
    ((W_lookup _ _ _ _ hj hi).eqTrans (weight_upper _ _ _ (lt_congr (.eqRefl _) ha.eqSymm hj)))
  have y := (power_at A' m' (i'+m') j hj).eqTrans (power_add _ _ _)
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr x (at_negative _ _ _ hj)).eqTrans
    ((multiply_negative_right _ _).eqTrans (negative_congr y.eqSymm)))

private theorem shift_index (i m : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (i+m) (m+m) := by ipra_le sl hi

theorem matched (A m D : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hD : Γ ⊢[PRAAx] le one D) (rank : Γ ⊢[PRAAx] regular A m)
    (h : Γ ⊢[PRAAx] close A m D) :
    Γ ⊢[PRAAx] fits A (relation A m) (negatives A m) m D := by
  unfold fits
  ipra_enter [hi] with [ha,hD,rank,h]
  ipra_scope i sh Δ shifting [A,m]
  have idx := shift_index i m' hi
  ipra_specialize h at (i+m') as e with [idx] using [close]
  have l := (at_modulus (powers A' m') m' i rank hi).eqTrans (embed_negative _)
  exact distance_congr l.eqSymm (moment _ _ _ ha hi).eqSymm (.eqRefl _) (.eqRefl _)
    (negative_distance _ _ _ _ hD (distance_symmetric _ _ _ _ hD e))

theorem near (A m H Q D R i : PTm n) (h : Γ ⊢[PRAAx] generator A m H Q D R)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
      distanceBounded (value (relation A m) m (entry A i)) (qnegative (power (entry A i) m))
        (cost m H Q) D := by
  unfold generator at h
  ipra_rcases h as ⟨ha,hH,hQ,b,sep,pay,ok,_⟩
  have rank := certified _ _ _ _ _ ha hH hQ b sep pay ok
  have f := matched _ _ _ ha (le_trans (Common.one_le_succ _) pay) rank ok
  exact distance_congr (readback _ _ _ _ ha hi) (at_negative _ _ _ hi) (.eqRefl _) (.eqRefl _)
    (at_image _ _ _ _ _ _ _ _ _ ha hH hQ b sep pay ok (height _ _ _ b) f hi)

#print axioms moment
#print axioms matched
#print axioms near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorRelation
