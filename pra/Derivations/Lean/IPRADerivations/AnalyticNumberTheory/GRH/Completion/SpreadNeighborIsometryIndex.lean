import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantPull
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSignedSquare

/-! The index of the marked similarity is fixed by the two
unscaled trace determinants. The common multiple Δ is already
available for the trace dual. Multiplying through before taking
the absolute value avoids inversion of either trace determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometryIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborCramerClearing (magnitude)
open SpreadNeighborIntegral (integral)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceForm (pull)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X S T U N p Δ r : PTm n}

theorem weigh {a b s t : PTm n} (w : PTm n)
    (e : Γ ⊢[PRAAx] qmul a t ≐ qmul b s) :
    Γ ⊢[PRAAx] qmul (qmul w t) a ≐ qmul (qmul w s) b :=
  (qmul_associative _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans
      (e.eqTrans (qmul_commutative _ _)))).eqTrans (qmul_associative _ _ _).eqSymm)

theorem square (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (b : Γ ⊢[PRAAx] scaled U S (signed (p*p) zero) N) :
    Γ ⊢[PRAAx] qmul (qmul (scalarDet X N) (scalarDet X N)) (scalarDet T N) ≐
      qmul (signed (pw p N * pw p N) zero) (scalarDet S N) :=
  (SpreadNeighborDeterminantPull.pullback _ hx).eqSymm.eqTrans
    ((SpreadNeighborDeterminantPull.congr a).eqTrans (SpreadNeighborDeterminantScaling.square b))

theorem index (hd : Γ ⊢[PRAAx] le one Δ) (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (b : Γ ⊢[PRAAx] scaled U S (signed (p*p) zero) N)
    (hs : Γ ⊢[PRAAx] qmul r (scalarDet S N) ≐ signed Δ zero)
    (ht : Γ ⊢[PRAAx] qmul r (scalarDet T N) ≐ signed Δ zero) :
    Γ ⊢[PRAAx] magnitude X N (pw p N) :=
  SpreadNeighborSignedSquare.index hd hx ((qmul_congr ht.eqSymm (.eqRefl _)).eqTrans
    ((weigh r (square hx a b)).eqTrans (qmul_congr hs (.eqRefl _))))

theorem at_prime (good : Γ ⊢[PRAAx] neg (rem Δ p ≐ zero)) (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (b : Γ ⊢[PRAAx] scaled U S (signed (p*p) zero) N)
    (hs : Γ ⊢[PRAAx] qmul r (scalarDet S N) ≐ signed Δ zero)
    (ht : Γ ⊢[PRAAx] scalarDet T N ≐ scalarDet S N) :
    Γ ⊢[PRAAx] magnitude X N (pw p N) := by
  refine index ?_ hx a b hs ((qmul_congr (.eqRefl _) ht).eqTrans hs)
  ipra_rcases zero_or_succ Δ as z | h with [good]
  · exact .botE _ (good.impE ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)))
  exact Common.one_le_of_pos h

#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometryIndex
